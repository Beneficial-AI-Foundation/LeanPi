#!/usr/bin/env python3
"""Export the primary spec descriptions and proof names recorded by SpecGraph."""

import csv
import json
import re
from collections import defaultdict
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
WORDS = re.compile(r'[A-Z]+(?=[A-Z][a-z]|\d|$)|[A-Z]?[a-z]+|\d+')


def topic_title(stem):
    words = WORDS.findall(stem)
    return ' '.join(word if index == 0 or word.isupper() else word.lower()
                    for index, word in enumerate(words))


def source_hash(path):
    checksum = 0xcbf29ce484222325
    for byte in path.read_bytes():
        checksum = ((checksum ^ byte) * 0x100000001b3) & 0xffffffffffffffff
    return str(checksum)


def rows(graph):
    by_module = defaultdict(list)
    for spec in graph.values():
        if spec['class'] == 'PRIMARY':
            by_module[spec['module']].append(spec)
    order = {stem: index for index, stem in enumerate(TOPICS)}
    for category in CATEGORIES:
        yield category, '', '', ''
        files = sorted(
            (PRIMARY / category).glob('*.lean'),
            key=lambda path: (order.get(path.stem, len(order)), path.name),
        )
        for path in files:
            module = '.'.join(path.relative_to(SPEC.parent).with_suffix('').parts)
            entries = by_module.pop(module, [])
            checksum = source_hash(path)
            if not entries or any(entry['source_hash'] != checksum for entry in entries):
                raise ValueError(f'Regenerate SpecGraph for {module}')
            yield '', topic_title(path.stem), '', ''
            for entry in sorted(entries, key=lambda spec: (spec['line'], spec['column'])):
                yield '', '', entry['description'], entry['proof']
    if by_module:
        raise ValueError(f'Primary modules missing from source: {", ".join(sorted(by_module))}')


def main():
    graph = json.loads((SPEC / 'dependencies.json').read_text(encoding='utf-8'))
    entries = list(rows(graph))
    with (ROOT / 'specs.csv').open('w', encoding='utf-8', newline='') as file:
        output = csv.writer(file, lineterminator='\n')
        output.writerow(('Folder', 'Topic', 'Specification description', 'Lean name'))
        output.writerows(entries)


if __name__ == '__main__':
    main()
