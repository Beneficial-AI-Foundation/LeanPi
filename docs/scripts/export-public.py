#!/usr/bin/env python3
"""Copy the rendered book to a publication folder and remove every local path from the copy.

`lake exe vbp build` writes the absolute path of the build directory into some of its files
(`xref.json`, `-verso-data/blueprint-manifest.json` and the data embedded in `find/index.html`).
This script checks both input trees for symbolic links before copying, writes into a staging
directory, optionally merges the rendered slides under `<destination>/slides/`, removes unused
Verso developer notes (`-verso-search/README.txt`), rewrites every local repository or home path to
a path relative to the repository root, and fails when any `file://` URL with a path/host, local
absolute path (`/Users/`, `/home/`, `/tmp/`, `/opt/`, `/var/`, `/mnt/`, `/root/`, `/Volumes/`,
`/etc/`, `/Library/`, `/nix/`, `/private/tmp/`, `/private/var/`), or CI workspace path
(`GITHUB_WORKSPACE`, `RUNNER_TEMP`, `RUNNER_TOOL_CACHE`) remains in file contents or in file or
folder names. It also requires a 40-digit expected commit SHA and fails when any repository source
link names another ref or leaves an unresolved `{revision}` placeholder. With
`--repin-commit-links`, it first points every source link that names a commit SHA at the expected
commit: Verso Blueprint writes the build's Git HEAD into a chapter when the chapter compiles, so
chapters reused from an exact build-cache hit name the older commit that compiled them. The staging
directory replaces `<destination>` only after all checks pass.

Run it from any directory:

    python3 docs/scripts/export-public.py --destination _site [--slides docs/_out/slides] [--source-revision COMMIT]
"""
from __future__ import annotations

import argparse
import os
import re
import shutil
import sys
import tempfile
from pathlib import Path

BOOK = Path(__file__).resolve().parents[1]
REPOSITORY = BOOK.parent
SOURCE_LINK = re.compile(
    rb'Beneficial-AI-Foundation(?:/|\\/)LeanPi(?:/|\\/)(?:blob|tree|raw)(?:/|\\/)([^/"\'\s<>#?\\]+)'
)
# A source link that names a commit SHA, in plain or JSON-escaped (`\/`) form.
COMMIT_LINK = re.compile(
    r'((?:/|\\/){2}github\.com(?:/|\\/)Beneficial-AI-Foundation(?:/|\\/)LeanPi(?:/|\\/)(?:blob|tree|raw)(?:/|\\/))[0-9a-f]{40}'
    r'(?=[/"\'\s<>#?\\]|$)'
)
# A local path or file URL in plain, JSON-escaped (`\/`) form or with percent-encoded slashes.
LOCAL_PATH = re.compile(
    rb'(?:file:(?:(?:/|\\/|%2[Ff]){3}|(?:/|\\/|%2[Ff]){2}[A-Za-z0-9._-]+(?:/|\\/|%2[Ff]))|'
    rb'(?:/|\\/|%2[Ff])(?:Users|home|tmp|opt|var|mnt|root|Volumes|etc|Library|nix|'
    rb'private(?:/|\\/|%2[Ff])(?:tmp|var))(?:/|\\/|%2[Ff]))'
)
CI_PATH_ENV_VARS = ('GITHUB_WORKSPACE', 'RUNNER_TEMP', 'RUNNER_TOOL_CACHE')
TEXT_SUFFIXES = {'.html', '.json', '.js', '.mjs', '.css', '.txt', '.md', '.svg', '.map', '.xml'}


def build_roots() -> list[Path]:
    """The directories whose absolute paths the build may have written: longest first."""
    roots = {REPOSITORY, Path.home()}
    workspace = os.environ.get('GITHUB_WORKSPACE', '').strip()
    if workspace:
        roots.add(Path(workspace))
    roots |= {root.resolve() for root in roots}
    return sorted(roots, key=lambda root: len(str(root)), reverse=True)


def build_ci_path_regex() -> re.Pattern[bytes] | None:
    """Regex matching CI workspace/temp/cache directories in plain or JSON-escaped form, or with URL-encoded slashes."""
    raw_paths: set[str] = set()
    for var in CI_PATH_ENV_VARS:
        val = os.environ.get(var, '').strip()
        if not val:
            continue
        p = Path(val)
        for candidate in (val, str(p), str(p.resolve())):
            cleaned = candidate.rstrip('/')
            if cleaned and cleaned != '/':
                raw_paths.add(cleaned)
    if not raw_paths:
        return None
    patterns: list[bytes] = []
    for path_str in sorted(raw_paths, key=len, reverse=True):
        parts = [re.escape(seg.encode('utf-8')) for seg in path_str.split('/')]
        sep = rb'(?:/|\\/|%2[Ff])'
        patterns.append(sep.join(parts) + rb'(?=$|[/\\"\'\s<>#?%]|%2[Ff])')
    return re.compile(b'(?:' + b'|'.join(patterns) + b')')


def find_symlinks(root: Path) -> list[Path]:
    """Return every symbolic link at or inside `root` without following any symlink."""
    found: list[Path] = []
    if root.is_symlink():
        return [root]
    stack = [root]
    while stack:
        current = stack.pop()
        with os.scandir(current) as entries:
            for entry in sorted(entries, key=lambda e: e.name):
                entry_path = Path(entry.path)
                if entry.is_symlink():
                    found.append(entry_path)
                elif entry.is_dir(follow_symlinks=False):
                    stack.append(entry_path)
    return found


def relativise(text: str, roots: list[Path]) -> str:
    """Turn an absolute path under the repository into a path relative to the repository root.
    A path under the home directory but outside the repository loses its home prefix."""
    for root in roots:
        for spelling, slash in ((str(root), '/'), (str(root).replace('/', '\\/'), '\\/')):
            # `root/rest` becomes `rest`; a bare `root` becomes `.`
            text = text.replace(spelling + slash, '')
            text = re.sub(re.escape(spelling) + r'(?![\w.-])', '.', text)
    return text


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    parser.add_argument('--source', type=Path, default=BOOK / '_out/site/html-multi',
                        help='rendered book (default: docs/_out/site/html-multi)')
    parser.add_argument('--slides', type=Path, default=None,
                        help='optional rendered slides folder to include under <destination>/slides/')
    parser.add_argument('--destination', type=Path, default=BOOK / '_out/site/public',
                        help='publication folder, replaced if it exists (default: docs/_out/site/public)')
    parser.add_argument('--source-revision',
                        help='commit that the source links must name (default: docs/source-revision)')
    parser.add_argument('--repin-commit-links', action='store_true',
                        help='point source links that name a commit at --source-revision; only for '
                             'chapters reused from an exact build-cache hit, which have the same sources')
    args = parser.parse_args()

    if args.source.is_symlink():
        sys.exit(f'export failed:\n  {args.source}: input directory is a symbolic link')
    if args.destination.is_symlink() or (args.destination.exists() and not args.destination.is_dir()):
        sys.exit(f'export failed:\n  {args.destination}: destination exists and is not a folder')
    source, destination = args.source.resolve(), args.destination.resolve()
    if not (source / 'index.html').is_file():
        sys.exit(f'{source}/index.html does not exist: build the book with `lake exe vbp build` first')
    if destination == source or source in destination.parents or destination in source.parents:
        sys.exit('the destination must be a folder of its own, outside the rendered book')

    slides = None
    if args.slides is not None:
        if args.slides.is_symlink():
            sys.exit(f'export failed:\n  {args.slides}: slides input directory is a symbolic link')
        slides = args.slides.resolve()
        if not (slides / 'index.html').is_file():
            sys.exit(f'{slides}/index.html does not exist: build the slides first')
        if destination == slides or slides in destination.parents or destination in slides.parents:
            sys.exit('the destination must be outside the slides folder')

    # Reject symlinks in both input trees before following or copying them.
    input_symlinks = find_symlinks(source)
    if slides is not None:
        input_symlinks.extend(find_symlinks(slides))
    if input_symlinks:
        print('export failed:', *(f'{p}: symbolic link in input tree' for p in input_symlinks),
              sep='\n  ', file=sys.stderr)
        return 1

    expected = args.source_revision
    if expected is None:
        pin = BOOK / 'source-revision'
        if not pin.is_file():
            sys.exit(f'missing {pin}: pass --source-revision or create docs/source-revision')
        expected = pin.read_text().strip()
    if not re.fullmatch(r'[0-9a-f]{40}', expected):
        sys.exit(f'not a 40-digit lowercase hexadecimal commit hash: {expected!r}')

    destination.parent.mkdir(parents=True, exist_ok=True)
    tmp_root = Path(tempfile.mkdtemp(prefix=f'.{destination.name}.export-', dir=destination.parent))
    staging = tmp_root / 'staging'
    try:
        shutil.copytree(source, staging, symlinks=True)
        verso_search_readme = staging / '-verso-search' / 'README.txt'
        if verso_search_readme.is_file() and not verso_search_readme.is_symlink():
            verso_search_readme.unlink()
        if slides is not None:
            shutil.copytree(slides, staging / 'slides', symlinks=True)

        roots = build_roots()
        ci_path_re = build_ci_path_regex()
        revisions: set[str] = set()
        rewritten, problems = 0, []
        for path in sorted(staging.rglob('*')):
            rel = path.relative_to(staging)
            rel_posix = rel.as_posix()
            # Check file and folder names (plain and with leading/trailing slashes for root-like names).
            name_probe = ('/' + rel_posix + ('/' if path.is_dir() and not path.is_symlink() else '')).encode('utf-8', 'surrogateescape')
            if LOCAL_PATH.search(name_probe) or (ci_path_re is not None and ci_path_re.search(name_probe)):
                problems.append(f'{rel}: file or folder name contains a forbidden local path')
            if path.is_symlink():
                problems.append(f'{rel}: symbolic link')
                continue
            if not path.is_file():
                continue
            data = path.read_bytes()
            if path.suffix.lower() in TEXT_SUFFIXES:
                text = data.decode('utf-8')
                clean = relativise(text, roots)
                if args.repin_commit_links:
                    clean = COMMIT_LINK.sub(lambda m: m.group(1) + expected, clean)
                if clean != text:
                    path.write_text(clean, encoding='utf-8')
                    rewritten += 1
                data = clean.encode('utf-8')
            revisions |= {m.group(1).decode('utf-8', 'replace') for m in SOURCE_LINK.finditer(data)}
            for match in LOCAL_PATH.finditer(data):
                around = data[max(0, match.start() - 40):match.end() + 40].decode('utf-8', 'replace')
                problems.append(f'{rel}: local path remains near {around!r}')
                break
            if ci_path_re is not None:
                for match in ci_path_re.finditer(data):
                    around = data[max(0, match.start() - 40):match.end() + 40].decode('utf-8', 'replace')
                    problems.append(f'{rel}: CI path remains near {around!r}')
                    break
            if b'{revision}' in data:
                problems.append(f'{rel}: unresolved {{revision}} placeholder')

        wanted = {expected}
        if not revisions:
            problems.append('no link to the source of the repository found: did the book lose its source links?')
        elif revisions != wanted:
            problems.append(f'links to the source name the refs {sorted(revisions)}; expected {sorted(wanted)}')

        if problems:
            print('export failed:', *problems, sep='\n  ', file=sys.stderr)
            return 1

        (staging / '.nojekyll').write_text('')

        previous = tmp_root / 'previous'
        had_previous = destination.exists() or destination.is_symlink()
        if had_previous:
            destination.rename(previous)
        try:
            staging.rename(destination)
        except Exception:
            if had_previous and previous.exists() and not destination.exists():
                previous.rename(destination)
            raise
    finally:
        shutil.rmtree(tmp_root, ignore_errors=True)

    print(f'exported {destination}: {rewritten} files rewritten, source links name {sorted(revisions)[0]}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
