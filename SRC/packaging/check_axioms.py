#!/usr/bin/env python3
"""Check the Lean names in the fourth column of specs.csv.

Run from the Lake project after building the supplied import modules.
Usage: check_axioms.py SPECS_CSV PROOF_NAMESPACE IMPORT_MODULE ...
"""

import csv
import fnmatch
import re
import subprocess
import sys
import tempfile
from pathlib import Path


HEADER = ['Folder', 'Topic', 'Specification description', 'Lean name']
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
NAME = re.compile(r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*")
RESULT = re.compile(r"^'(.+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                    re.MULTILINE)


def proof_names(path, namespace):
    names = []
    with path.open(encoding='utf-8-sig', newline='') as source:
        rows = csv.reader(source)
        if next(rows, []) != HEADER:
            sys.exit(f'{path}: wrong catalog header')
        for number, row in enumerate(rows, start=2):
            if len(row) != 4:
                sys.exit(f'{path}:{number}: expected four columns')
            description, name = (value.strip() for value in row[2:])
            if bool(description) != bool(name):
                sys.exit(f'{path}:{number}: a specification needs a description and a proof name')
            if name:
                full = name if '.' in name else f'{namespace}.{name}'
                if not NAME.fullmatch(full):
                    sys.exit(f'{path}:{number}: invalid Lean name {full!r}')
                names.append(full)
    if not names or len(set(names)) != len(names):
        sys.exit(f'{path}: expected at least one proof name and no duplicates')
    return names


def allowed_axioms():
    path = Path(__file__).with_name('allowed-axioms.txt')
    allowed = {}
    if path.exists():
        for number, line in enumerate(path.read_text(encoding='utf-8').splitlines(), start=1):
            parts = line.split('#', 1)[0].split()
            if parts:
                if len(parts) != 2:
                    sys.exit(f'{path}:{number}: expected a proof name and axiom pattern')
                allowed.setdefault(parts[0], []).append(parts[1])
    return allowed


def main():
    if len(sys.argv) < 4:
        sys.exit(__doc__)
    source, namespace, *modules = sys.argv[1:]
    names = proof_names(Path(source), namespace)
    if not all(NAME.fullmatch(module) for module in modules):
        sys.exit('invalid Lean import name')
    text = ''.join(f'import {module}\n' for module in modules)
    text += ''.join(f'#print axioms {name}\n' for name in names)
    with tempfile.TemporaryDirectory() as work:
        script = Path(work) / 'ReleaseAxioms.lean'
        script.write_text(text, encoding='utf-8')
        result = subprocess.run(['lake', 'env', 'lean', str(script)], capture_output=True, text=True)
    output = result.stdout + result.stderr
    if result.returncode:
        sys.exit(f'Lean axiom audit failed:\n{output}')
    observed = RESULT.findall(output)
    if [name for name, _ in observed] != names:
        sys.exit(f'Expected the axiom results for the catalog proofs in order:\n{output}')

    allowed = allowed_axioms()
    failures = []
    for name, axioms in observed:
        used = {axiom.strip() for axiom in axioms.split(',') if axiom.strip()} - STANDARD
        exceptions = {axiom for axiom in used
                      if any(fnmatch.fnmatchcase(axiom, pattern) for pattern in allowed.get(name, []))}
        if exceptions:
            print(f'Listed exceptions for {name}: {", ".join(sorted(exceptions))}')
        if used - exceptions:
            failures.append(f'{name}: {", ".join(sorted(used - exceptions))}')
    if failures:
        sys.exit('Non-standard axioms:\n' + '\n'.join(failures))
    print(f'Axioms checked for {len(names)} catalog proofs.')


if __name__ == '__main__':
    main()
