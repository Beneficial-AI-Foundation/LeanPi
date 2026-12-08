#!/usr/bin/env python3
"""Export the primary Lean specification comments at the repository root."""

import csv
import re
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SPECS = ROOT / 'SRC/LEAN/SPEC/LeanPiSpec/SPECS_FOR_HUMANS'
CATEGORIES = ('Security', 'Privacy', 'Stability', 'Correctness')
# Keep the user-facing properties before their lower-level checks.
TOPICS = {
    'ToolPermission': 'Tool permissions',
    'ProjectTrust': 'Project trust',
    'PackageSources': 'Package sources',
    'PromptRuns': 'Starting and stopping prompts',
    'BoundedPromptRuns': 'Ending prompts sent by a client',
    'SessionHistory': 'Conversation history',
    'ToolHistory': 'Tool results in conversation history',
    'SettingsAndTrustLocks': 'Settings and trust updates',
    'CredentialsLocks': 'Credential updates',
    'CredentialEntries': 'Credential entries',
    'LockClient': 'File lock rules',
    'BoundedSettingsLocks': 'Checked settings and trust updates',
    'BoundedCredentialsLocks': 'Checked credential updates',
}
MARKER = re.compile(r'/--\s*PRIMARY SPEC\b')
ENTRY = re.compile(
    r'/--\s*PRIMARY SPEC\b\s*(.*?)\s*-/\s*(?:def|abbrev|theorem)\s+(\w+)',
    flags=re.DOTALL,
)
NAMESPACE = re.compile(r'^namespace (Specs\.\w+)$', flags=re.MULTILINE)


def rows():
    names = set()
    order = {topic: index for index, topic in enumerate(TOPICS)}
    for category in CATEGORIES:
        files = sorted(
            (SPECS / category).glob('*.lean'),
            key=lambda path: (order.get(path.stem, len(order)), path.name),
        )
        if not files:
            yield category, '', f'No verified {category.lower()} specification.', ''
        for path in files:
            topic = TOPICS.get(path.stem, path.stem)
            source = path.read_text(encoding='utf-8')
            namespaces = NAMESPACE.findall(source)
            entries = ENTRY.findall(source)
            if len(namespaces) != 1 or not entries or len(entries) != len(MARKER.findall(source)):
                raise ValueError(f'Cannot extract the primary specifications in {path}')
            for prose, short_name in entries:
                name = f'{namespaces[0]}.{short_name}'
                if name in names:
                    raise ValueError(f'Duplicate primary specification: {name}')
                names.add(name)
                yield category, topic, ' '.join(prose.split()), name


def main():
    entries = list(rows())
    with (ROOT / 'specs.csv').open('w', encoding='utf-8', newline='') as file:
        output = csv.writer(file, lineterminator='\n')
        output.writerow(('Category', 'Topic', 'Description', 'Lean Name'))
        output.writerows(entries)


if __name__ == '__main__':
    main()
