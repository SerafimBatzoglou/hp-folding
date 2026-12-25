"""Restore one or both large Lean proof trees from the public v1.0.0 release."""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parent
URL = 'https://github.com/SerafimBatzoglou/hp-folding/releases/download/v1.0.0/'


def read_manifest(name):
    result = {}
    for line in (ROOT / 'manifests' / (name + '.sha256')).read_text().splitlines():
        digest, filename = line.split('  ', 1)
        if filename in result or Path(filename).is_absolute() or '..' in Path(filename).parts:
            raise ValueError(filename)
        result[filename] = digest
    return result


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as fp:
        for chunk in iter(lambda: fp.read(1024 * 1024), b''):
            h.update(chunk)
    return h.hexdigest()


def restore(system, cache, offline):
    modules = read_manifest(system + '-modules')
    needed = set()
    for filename, expected in modules.items():
        path = ROOT / filename
        if not path.exists():
            needed.add(filename)
        elif digest(path) != expected:
            raise SystemExit('Existing file differs. Move it aside before retrying: ' + filename)
    if not needed:
        print(f'{system}: all {len(modules):,} additional modules already match.')
        return
    cache.mkdir(parents=True, exist_ok=True)
    files = []
    for filename, expected in read_manifest(system + '-parts').items():
        dest = cache / filename
        if not dest.exists():
            if offline:
                raise SystemExit(f'Missing {dest}')
            print(f'Downloading {filename}', flush=True)
            partial = cache / (filename + '.partial')
            subprocess.run(['curl', '-fL', '--retry', '4', '-C', '-', '-o',
                            partial, URL + filename], check=True)
            if digest(partial) != expected:
                raise SystemExit(f'Wrong SHA-256. Remove {partial} and retry.')
            partial.replace(dest)
        elif digest(dest) != expected:
            raise SystemExit(f'Wrong SHA-256. Move {dest} aside and retry.')
        files.append(dest)
    print(f'{system}: checked {len(files)} parts. Unpacking {len(needed):,} modules.', flush=True)
    with subprocess.Popen(['cat', *files], stdout=subprocess.PIPE) as stream:
        with subprocess.Popen(['zstd', '-dcq'], stdin=stream.stdout, stdout=subprocess.PIPE) as dec:
            stream.stdout.close()
            with tarfile.open(mode='r|', fileobj=dec.stdout, bufsize=1024 * 1024) as archive:
                for item in archive:
                    if not item.isfile() or item.name not in modules or item.size > 16000000:
                        raise ValueError(item.name)
                    data = archive.extractfile(item).read()
                    if hashlib.sha256(data).hexdigest() != modules.pop(item.name):
                        raise ValueError('Wrong module digest: ' + item.name)
                    if item.name in needed:
                        path = ROOT / item.name
                        path.parent.mkdir(parents=True, exist_ok=True)
                        with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
                            f.write(data)
                        temp = Path(f.name)
                        try:
                            temp.chmod(0o644)
                            path.hardlink_to(temp)
                        finally:
                            temp.unlink()
            if dec.stdout.read().strip(b'\0') or dec.wait() or stream.wait() or modules:
                raise ValueError('Incomplete or invalid archive')
    print(f'{system}: restored {len(needed):,} Lean sources.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('system', choices=['square', 'fcc', 'both'])
    parser.add_argument('--cache', type=Path, default=ROOT / 'downloads',
                        help='directory for downloaded release parts')
    parser.add_argument('--offline', action='store_true', help='use cached parts only')
    args = parser.parse_args()
    for cmd in (['cat', 'zstd'] if args.offline else ['cat', 'zstd', 'curl']):
        if not shutil.which(cmd):
            raise SystemExit('Install ' + cmd + ' first.')
    for which in (['square', 'fcc'] if args.system == 'both' else [args.system]):
        restore(which, args.cache.resolve(), args.offline)
