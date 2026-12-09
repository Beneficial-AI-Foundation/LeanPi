#!/usr/bin/env python3
"""Export the primary Lean spec docstrings and proof names from SpecGraph."""

import csv
import json
import re
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
SPEC = ROOT / 'SRC/LEAN/SPEC'
PRIMARY = SPEC / 'LeanPiSpec/SPECS_FOR_HUMANS'
CATEGORIES = ('Security', 'Privacy', 'Stability', 'Correctness')
TOPICS = (
    'ToolPermission', 'ProjectTrust', 'PackageSources',
    'PromptRuns',
    'SettingsAndTrustLocks', 'CredentialsLocks', 'CredentialEntries', 'LockClient',
    'SessionHistory', 'ToolHistory',
)
MARKER = re.compile(r'/-- PRIMARY SPEC[ \t]*$', flags=re.MULTILINE)
ENTRY = re.compile(
    r'/-- PRIMARY SPEC[ \t]*\n(.*?)\s*-/\s*def\s+(\w+(?:\.\w+)*)\s*:\s*Prop\s*:=',
    re.DOTALL,
)
NAMESPACE = re.compile(r'^namespace (Specs(?:\.\w+)*)$', flags=re.MULTILINE)
WORDS = re.compile(r'[A-Z]+(?=[A-Z][a-z]|\d|$)|[A-Z]?[a-z]+|\d+')


def topic_title(stem):
    words = WORDS.findall(stem)
    return ' '.join(word if index == 0 or word.isupper() else word.lower()
                    for index, word in enumerate(words))


def rows(graph):
    expected = {name for name, spec in graph.items() if spec['class'] == 'PRIMARY'}
    seen = set()
    order = {stem: index for index, stem in enumerate(TOPICS)}
    for category in CATEGORIES:
        yield category, '', '', ''
        files = sorted(
            (PRIMARY / category).glob('*.lean'),
            key=lambda path: (order.get(path.stem, len(order)), path.name),
        )
        for path in files:
            source = path.read_text(encoding='utf-8')
            namespaces = NAMESPACE.findall(source)
            entries = ENTRY.findall(source)
            if not entries or len(entries) != len(MARKER.findall(source)):
                raise ValueError(f'Cannot extract the primary specifications in {path}')
            module = '.'.join(path.relative_to(SPEC.parent).with_suffix('').parts)
            yield '', topic_title(path.stem), '', ''
            for docstring, declaration in entries:
                if declaration.startswith('_root_.Specs.'):
                    name = declaration.removeprefix('_root_.Specs.')
                elif len(namespaces) == 1:
                    name = f'{namespaces[0]}.{declaration}'.removeprefix('Specs.')
                else:
                    raise ValueError(f'Cannot resolve {declaration} in {path}')
                if name in seen:
                    raise ValueError(f'Duplicate primary specification: {name}')
                if name not in expected or graph[name]['module'] != module or not graph[name]['proof']:
                    raise ValueError(f'Regenerate SpecGraph for {module} ({name})')
                seen.add(name)
                description = re.split(r'\n[ \t]*\n', docstring.strip(), maxsplit=1)[0]
                yield '', '', ' '.join(description.split()), graph[name]['proof']
    if missing := expected - seen:
        raise ValueError(f'Primary specifications missing from source: {", ".join(sorted(missing))}')


def main():
    graph = json.loads((SPEC / 'dependencies.json').read_text(encoding='utf-8'))
    entries = list(rows(graph))
    with (ROOT / 'specs.csv').open('w', encoding='utf-8', newline='') as file:
        output = csv.writer(file, lineterminator='\n')
        output.writerow(('Folder', 'Topic', 'Specification description', 'Lean name'))
        output.writerows(entries)


if __name__ == '__main__':
    main()
