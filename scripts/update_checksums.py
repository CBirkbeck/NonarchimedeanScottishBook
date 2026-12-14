#!/usr/bin/env python3
"""Regenerate SHA256SUMS for repository files, excluding build/ignored files.

Include tracked and untracked, non-ignored regular files so a prepared change can
be checksummed before committing. Git submodules are identified by their gitlink,
not by hashing their contents. Preserved original PDFs may be absent in a source
only working copy; their original digest is retained from the pinned commit.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def git(*args: str) -> str:
    return subprocess.check_output(['git', '-C', str(ROOT), *args], text=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exclude-prefix', action='append', default=[],
                        help='omit this path prefix from a separately published change')
    args = parser.parse_args()
    manifest = json.loads((ROOT / 'layout-manifest.json').read_text())
    candidates = set(git('ls-files', '-z', '--cached', '--others', '--exclude-standard').split('\0'))
    candidates.discard('')
    candidates.discard('SHA256SUMS')
    candidates.update(manifest['preserved_binary_paths'])

    def included(path: str) -> bool:
        return not any(path.startswith(prefix) for prefix in args.exclude_prefix)

    hashes: dict[str, str] = {}
    absent = []
    for path in sorted(filter(included, candidates)):
        file = ROOT / path
        if file.is_file():
            hashes[path] = hashlib.sha256(file.read_bytes()).hexdigest()
        elif path in manifest['preserved_binary_paths']:
            absent.append(path)
    if absent:
        original = git('show', manifest['original_commit'] + ':SHA256SUMS')
        original_hashes = {line[66:]: line[:64] for line in original.splitlines()}
        for path in absent:
            if path not in original_hashes:
                raise SystemExit(f'No original digest for preserved binary: {path}')
            hashes[path] = original_hashes[path]
    output = ''.join(f'{digest}  {path}\n' for path, digest in sorted(hashes.items()))
    (ROOT / 'SHA256SUMS').write_text(output)
    print(f'Wrote {len(hashes)} file digests; preserved {len(absent)} original binary digests.')


if __name__ == '__main__':
    main()
