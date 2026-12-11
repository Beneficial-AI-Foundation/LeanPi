#!/usr/bin/env python3
"""Pack a directory under its own name with stable paths, modes and timestamps."""

import os
import stat
import sys
import tempfile
import time
import zipfile
from pathlib import Path


def entries(root):
    paths = [root]
    for directory, subdirs, files in os.walk(root):
        paths.extend(Path(directory) / name for name in subdirs + files)
    return sorted(paths, key=lambda path: path.relative_to(root.parent).as_posix().encode())


def main():
    if len(sys.argv) != 3:
        sys.exit(f'Usage: {sys.argv[0]} DIRECTORY OUT_ZIP')
    root, output = (Path(arg).resolve() for arg in sys.argv[1:])
    if not root.is_dir() or output == root or root in output.parents:
        sys.exit('Expected a directory and an output path outside it')
    epoch = int(os.environ['SOURCE_DATE_EPOCH'])
    timestamp = time.gmtime(max(epoch, 315532800))[:6]
    with tempfile.NamedTemporaryFile(dir=output.parent, delete=False) as handle:
        temporary = Path(handle.name)
    try:
        with zipfile.ZipFile(temporary, 'w') as archive:
            for path in entries(root):
                name = path.relative_to(root.parent).as_posix()
                mode = path.lstat().st_mode
                is_directory = stat.S_ISDIR(mode)
                info = zipfile.ZipInfo(name + ('/' if is_directory else ''), timestamp)
                info.create_system = 3
                if is_directory:
                    info.external_attr = ((stat.S_IFDIR | 0o755) << 16) | 0x10
                    archive.writestr(info, b'')
                elif stat.S_ISLNK(mode):
                    info.external_attr = (stat.S_IFLNK | 0o755) << 16
                    archive.writestr(info, os.fsencode(os.readlink(path)))
                elif stat.S_ISREG(mode):
                    permissions = 0o755 if mode & 0o111 else 0o644
                    info.external_attr = (stat.S_IFREG | permissions) << 16
                    archive.writestr(info, path.read_bytes(), zipfile.ZIP_DEFLATED, 9)
                else:
                    sys.exit(f'Unsupported file type: {path}')
        temporary.chmod(0o644)
        temporary.replace(output)
    finally:
        if temporary.exists():
            temporary.unlink()


if __name__ == '__main__':
    main()
