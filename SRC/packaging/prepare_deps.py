#!/usr/bin/env python3
"""Verify release inputs and prepare Lake's local package overrides."""

import hashlib
import json
import shutil
import subprocess
import sys
import zipfile
from pathlib import Path


PINS = Path(__file__).with_name('sources.json')


def checked_input(deps, pin):
    path = deps / pin['name'] / pin['file']
    digest = hashlib.sha256()
    with path.open('rb') as data:
        for chunk in iter(lambda: data.read(1024 * 1024), b''):
            digest.update(chunk)
    if digest.hexdigest() != pin['sha256']:
        raise ValueError(f'SHA-256 mismatch for {path}')
    return path


def unpack_tar(archive, target):
    target.mkdir()
    subprocess.run(
        ['tar', '-xzf', str(archive), '--strip-components=1', '-C', str(target)],
        check=True,
    )


def prepare(project, deps, work, platform):
    pins = json.loads(PINS.read_text(encoding='utf-8'))
    manifest = json.loads((project / 'lake-manifest.json').read_text(encoding='utf-8'))
    packages = manifest['packages']
    lake_pins = {pin['name']: pin for pin in pins['lake']}
    if {(pkg['name'], pkg['rev']) for pkg in packages} != {
        (pin['name'], pin['version']) for pin in lake_pins.values()
    }:
        raise ValueError('release Lake sources must match lake-manifest.json')

    # Check every input before unpacking or publishing an override.
    files = {pin['name']: checked_input(deps, pin)
             for pin in pins['lake'] + pins[platform]}
    local = work / 'packages'
    local.mkdir()
    overrides = []
    for pkg in packages:
        name = pkg['name']
        target = local / name
        unpack_tar(files[name], target)
        overrides.append({
            'type': 'path', 'name': name, 'dir': str(target),
            'inherited': pkg['inherited'], 'scope': pkg['scope'],
            'configFile': pkg['configFile'], 'manifestFile': pkg['manifestFile'],
        })

    # Keep enum generation and FFI compilation. Supply the verified local bundle
    # to the pinned cvc5 target at the point where it would download the same file.
    cvc5 = local / 'cvc5'
    cvc5_source = next(pin['name'] for pin in pins[platform] if pin['name'].startswith('cvc5-'))
    shutil.copyfile(files[cvc5_source], cvc5 / 'release-cvc5.zip')
    config = cvc5 / 'lakefile.lean'
    source = config.read_text(encoding='utf-8')
    download = '    download url zipPath\n'
    if source.count(download) != 1:
        raise ValueError('pinned cvc5 Lake download target changed')
    config.write_text(source.replace(
        download,
        '    IO.FS.writeBinFile zipPath (← IO.FS.readBinFile (pkg.dir / "release-cvc5.zip"))\n',
    ), encoding='utf-8')

    # The pinned Auto target uses this path before considering a download.
    build = local / 'auto' / '.lake' / 'build'
    build.mkdir(parents=True)
    macos = platform == 'macos-arm64'
    zipper_source = 'zipperposition-macos' if macos else 'zipperposition-linux'
    name = 'zipperposition-bin-macos-big-sur.exe' if macos else 'zipperposition.exe'
    with zipfile.ZipFile(files[zipper_source]) as archive:
        with archive.open(name) as src, (build / name).open('wb') as dest:
            shutil.copyfileobj(src, dest)
    (build / name).chmod(0o755)
    if macos:
        unpack_tar(files['libyaml'], work / 'libyaml-src')
        unpack_tar(files['node'], work / 'node')

    lake_dir = project / '.lake'
    lake_dir.mkdir(exist_ok=True)
    path = lake_dir / 'package-overrides.json'
    path.write_text(json.dumps({'version': manifest['version'], 'packages': overrides}) + '\n',
                    encoding='utf-8')


def main():
    if len(sys.argv) != 5:
        sys.exit(f'Usage: {sys.argv[0]} PROJECT DEPS WORK PLATFORM')
    project, deps, work = (Path(arg).resolve() for arg in sys.argv[1:4])
    prepare(project, deps, work, sys.argv[4])


if __name__ == '__main__':
    main()
