"""Run stock Nanoda on the complete Ratio proof stream. No checker patches.

The two negative controls use separate tiny throwaway exports. The main
stream is passed through byte for byte, with delivery counted and hashed.
"""
import argparse
from collections import Counter
from datetime import datetime, timezone
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import resource
import subprocess as sp
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
DIR = HERE.parent / '.scratch' / 'nanoda'
CONFIG = HERE / 'nanoda.json'
PROOF = DIR / 'ratio.ndjson'
PART = DIR / 'ratio.ndjson.part'
AXIOMS = ['Classical.choice', 'Quot.sound', 'propext']
ROOTS = {'Ratio.twoThirds', 'Ratio.t13'}
DECLS = (b'{"def":', b'{"thm":', b'{"inductive":', b'{"quot":',
         b'{"axiom":', b'{"opaque":')
QUOT = {'Quot': 'type', 'Quot.mk': 'ctor', 'Quot.ind': 'ind', 'Quot.lift': 'lift'}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    h = sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(2**20), b''):
            h.update(block)
    return h.hexdigest()


def utc():
    return datetime.now(timezone.utc).isoformat(timespec='seconds')


def save(name, record):
    tmp = DIR / (name + '.tmp')
    tmp.write_text(json.dumps(record, indent=2, sort_keys=True) + '\n')
    tmp.replace(DIR / name)


def environment():
    root = Path(sp.check_output(['lean', '--print-prefix'], text=True, cwd=HERE).strip())
    env = dict(os.environ, LEAN_SYSROOT=str(root), LEAN_NUM_THREADS='1',
               RAYON_NUM_THREADS='1', PATH=str(root / 'bin') + os.pathsep + os.environ['PATH'])
    return root / 'bin', env


def controls(bin_dir, env):
    config = json.loads(CONFIG.read_text())
    require(config == dict(use_stdin=True, num_threads=1, nat_extension=True,
                           string_extension=True, unpermitted_axiom_hard_error=True,
                           permitted_axioms=AXIOMS), 'unexpected Nanoda configuration')
    with tempfile.TemporaryDirectory(dir=DIR) as td:
        def run(cmd, data=None, error=None):
            proc = sp.run(cmd, cwd=td, env=dict(env, LEAN_PATH=td), input=data,
                          stdout=sp.PIPE, stderr=sp.PIPE, timeout=90)
            if error is None:
                require(proc.returncode == 0, (cmd, proc.stderr[:500]))
            else:
                require(proc.returncode != 0 and error in proc.stdout + proc.stderr,
                        ('unexpected negative control', proc.returncode, proc.stderr[:500]))
            return proc.stdout

        def export(mod, src, thm):
            Path(td, mod+'.lean').write_text(src)
            run(['lean', '-j1', '-o', mod+'.olean', mod+'.lean'])
            return run(['leanexport', mod, '--', thm])

        nano = [bin_dir / 'nanoda_bin', CONFIG]
        good = export('Pilot', 'theorem pilot : (0 : Nat) = 0 := rfl\n', 'pilot')
        require(not run(nano, good), 'unexpected control output')
        start, last = good.rstrip().rsplit(b'\n', 1)
        end = json.loads(last)
        end['thm']['value'] = end['thm']['type']
        bad = start + b'\n' + json.dumps(end, separators=(',', ':')).encode() + b'\n'
        run(nano, bad, b'assertion failed: self.def_eq(u, v)')
        extra = export('Forbidden', 'axiom extraRatioAxiom : False\n'
                       'theorem forbidden : False := extraRatioAxiom\n', 'forbidden')
        run(nano, extra, b'unpermitted axiom "extraRatioAxiom"')
    return dict(configuration=config, nanoda_sha256=digest(nano[0]),
                leanexport_sha256=digest(bin_dir / 'leanexport'),
                accepted_true_equality=True, rejected_type_as_proof=True,
                rejected_extra_axiom=True)


def inventory(path):
    # Read declaration and name entries directly, without relying on the
    # exporter's progress messages or loading the term graph into Python.
    names = ['']
    claimed = set()
    roots = {}
    props = set()
    allowed = []
    primitives = {}
    kinds = Counter()
    h = sha256()
    prop_head = None
    with path.open('rb') as f:
        meta = f.readline()
        h.update(meta)
        info = json.loads(meta)['meta']
        require(info['lean']['version'] == '4.36.0', info)
        for raw in f:
            h.update(raw)
            if raw.startswith(b'{"in":'):
                item = json.loads(raw)
                part = item.get('str', item.get('num'))
                prefix = part['pre']
                require(item['in'] == len(names) and 0 <= prefix < len(names), 'name order')
                atom = str(part.get('str', part.get('i')))
                name = (names[prefix] + '.' if prefix else '') + atom
                if name == 'Ratio.TwoThirds':
                    prop_head = b'{"const":{"name":' + str(len(names)).encode() + b','
                names.append(name)
            elif prop_head is not None and raw.startswith(prop_head):
                props.add(json.loads(raw)['ie'])
            elif raw.startswith(DECLS):
                (kind, entry), = json.loads(raw).items()
                kinds[kind] += 1
                group = (entry['types'] + entry['ctors'] + entry['recs']
                         if kind == 'inductive' else [entry])
                for item in group:
                    idx = item['name']
                    require(0 < idx < len(names) and idx not in claimed, 'repeated declaration')
                    claimed.add(idx)
                    name = names[idx]
                    if kind in ('inductive', 'axiom', 'opaque'):
                        require(item.get('isUnsafe') is False, name)
                    if kind == 'def':
                        require(item['safety'] == 'safe', name)
                    if kind == 'quot':
                        primitives[name] = item['kind']
                    if kind == 'axiom':
                        allowed.append(name)
                    if kind == 'thm' and name in ROOTS:
                        require(name not in roots, name)
                        roots[name] = dict(type=item['type'], proof=item['value'])
    require(set(roots) == ROOTS, ('missing theorem', roots))
    require(roots['Ratio.twoThirds']['type'] in props, 'unexpected TwoThirds statement')
    require(sorted(allowed) == AXIOMS, ('unexpected axioms', allowed))
    require(primitives == QUOT and kinds['quot'] == 4, primitives)
    return dict(export_sha256=h.hexdigest(), export_bytes=path.stat().st_size,
                metadata=info, declarations=len(claimed), blocks=dict(kinds),
                roots=roots, axioms=sorted(allowed))


def check(replay):
    bin_dir, env = environment()
    tests = controls(bin_dir, env)
    state = dict(start_utc=utc(), supervisor=os.getpid(), phase='preparing',
                 source_commit=sp.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip(),
                 **tests)
    start = time.monotonic()
    last = 0
    count = 0
    hasher = sha256()
    checker = producer = None

    def record(phase, force=False):
        nonlocal last
        now = time.monotonic()
        if not force and now-last < 15:
            return
        last = now
        state.update(phase=phase, updated_utc=utc(), elapsed_seconds=round(now-start, 2),
                     delivered_bytes=count)
        save('status.json', state)

    try:
        record('preparing', True)
        if replay:
            proof = inventory(PROOF)
            state.update(proof)
            src = PROOF.open('rb')
        else:
            require(not PROOF.exists(), 'completed export exists, use --replay')
            sp.run(['lake', '--no-build', 'build', 'Ratio.Final'], check=True, env=env)
            env['LEAN_PATH'] = sp.check_output(
                ['lake', 'env', 'printenv', 'LEAN_PATH'], env=env, text=True).strip()
            with (DIR/'producer.log').open('wb') as log:
                producer = sp.Popen([bin_dir/'leanexport', 'Ratio.Final', '--',
                                     'Ratio.twoThirds', 'Ratio.t13'], env=env,
                                    stdout=sp.PIPE, stderr=log)
            state['exporter_pid'] = producer.pid
            src = producer.stdout
        with (DIR/'nanoda.log').open('wb') as log:
            checker = sp.Popen([bin_dir/'nanoda_bin', CONFIG], stdin=sp.PIPE, stdout=log,
                               stderr=sp.STDOUT, env=env)
        state['checker_pid'] = checker.pid
        phase = 'reading export' if replay else 'exporting and feeding Nanoda'
        record(phase, True)
        with src, checker.stdin, (open(os.devnull, 'wb') if replay else PART.open('wb')) as sink:
            while True:
                chunk = src.read(262144)
                if not chunk:
                    break
                sink.write(chunk)
                hasher.update(chunk)
                require(checker.stdin.write(chunk) == len(chunk), 'short write')
                count += len(chunk)
                record(phase)
            if producer:
                state['exporter_exit'] = producer.wait()
                require(state['exporter_exit'] == 0, 'leanexport failed')
        if producer:
            PART.replace(PROOF)
            record('auditing completed export', True)
            proof = inventory(PROOF)
            state.update(proof)
            save('inventory.json', proof)
        require(count == proof['export_bytes'] and hasher.hexdigest() == proof['export_sha256'],
                'stream and file do not match')
        record('checking', True)
        while checker.poll() is None:
            try:
                checker.wait(timeout=30)
            except sp.TimeoutExpired:
                record('checking')
        state['checker_exit'] = checker.returncode
        state['output_bytes'] = (DIR/'nanoda.log').stat().st_size
        state['max_child_rss'] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        require(checker.returncode == 0 and state['output_bytes'] == 0, 'Nanoda rejected the proof')
        require(digest(PROOF) == proof['export_sha256'], 'export changed')
        require(digest(bin_dir/'nanoda_bin') == tests['nanoda_sha256'] and
                json.loads(CONFIG.read_text()) == tests['configuration'], 'checker or settings changed')
        state.update(end_utc=utc(), delivered_sha256=hasher.hexdigest())
        record('accepted', True)
        save('accepted.json', state)
        print('Nanoda accepted both theorems', proof['export_sha256'], flush=True)
    except BaseException as exc:
        for child in (producer, checker):
            if child is not None and child.poll() is None:
                child.terminate()
                child.wait()
        if checker:
            state['checker_exit'] = checker.returncode
        state['error'] = str(exc)[:500]
        record('failed', True)
        raise


if __name__ == '__main__':
    os.chdir(HERE)
    os.nice(5)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true', help='read the completed export again')
    args = parser.parse_args()
    DIR.mkdir(exist_ok=True, parents=True)
    with (DIR/'run.lock').open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        require(not (DIR/'accepted.json').exists(), 'preserve the existing acceptance receipt')
        check(args.replay)
