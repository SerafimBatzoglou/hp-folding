"""Export the HP3D public theorems once, atomically, with the pinned Lean exporter."""
from hashlib import sha256
from pathlib import Path
import fcntl
import json
import os
import shutil
import subprocess as sp
import sys

LEAN = Path(__file__).resolve().parents[1]
WORK = LEAN.parent / ".scratch" / "nanoda"
ROOTS = ["HP3D.three_quarters_machine", "HP3D.three_quarters_against_all",
         "HP3D.three_quarters_optimum", "HP3D.three_quarters"]
PROOF = WORK / "hp3d.ndjson"
MANIFEST = WORK / "export.json"


def require(ok, why):
    if not ok:
        raise ValueError(why)


def digest(path):
    with path.open("rb") as stream:
        return sha256_file(stream)


def sha256_file(stream):
    h = sha256()
    for block in iter(lambda: stream.read(1 << 20), b""):
        h.update(block)
    return h.hexdigest()


def flush(f):
    f.flush()
    os.fsync(f.fileno())
    if sys.platform == "darwin":
        fcntl.fcntl(f.fileno(), fcntl.F_FULLFSYNC)


def save(path, obj):
    tmp = path.with_suffix(path.suffix + ".tmp")
    with tmp.open("w") as f:
        json.dump(obj, f, sort_keys=True, indent=2)
        f.write("\n")
        flush(f)
    tmp.replace(path)
    fd = os.open(path.parent, os.O_RDONLY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def lock():
    WORK.mkdir(exist_ok=True, parents=True)
    f = (WORK / "run.lock").open("a+")
    fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
    return f


def git(*args):
    return sp.check_output(["git", *args], cwd=LEAN, text=True).strip()


def source():
    paths = ["HP3D", "CubicHP", "FccHP", "HP3D.lean", "lake-manifest.json",
             "lakefile.toml", "lean-toolchain"]
    require(not git("status", "--porcelain", "--", *paths), "uncommitted proof inputs")
    return sha256(git("ls-tree", "HEAD", "--", *paths).encode()).hexdigest()


def export():
    if MANIFEST.exists():
        raise SystemExit("Export already recorded. Use nanoda_run.py to replay it.")
    start = source()
    root = Path(sp.check_output(["lean", "--print-prefix"], text=True, cwd=LEAN).strip())
    exe = root / "bin" / "leanexport"
    env = dict(os.environ, LEAN_SYSROOT=str(root), LEAN_NUM_THREADS="1",
               TMPDIR=str(WORK), PATH=str(root / "bin") + os.pathsep + os.environ["PATH"])
    sp.run(["lake", "--no-build", "build", "HP3D.ThreeQuarters"], cwd=LEAN,
           env=env, check=True)
    env["LEAN_PATH"] = sp.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                      env=env, text=True, cwd=LEAN).strip()
    data = dict(source_commit=git("rev-parse", "HEAD"), sources_sha256=start,
                roots=ROOTS, leanexport_sha256=digest(exe))
    part = WORK / "hp3d.ndjson.part"
    h = sha256()
    total = 0
    with part.open("wb") as dst, (WORK / "export.log").open("wb") as log:
        with sp.Popen([exe, "HP3D.ThreeQuarters", "--", *ROOTS], env=env,
                      cwd=LEAN, stderr=log, stdout=sp.PIPE) as p:
            try:
                for b in iter(lambda: p.stdout.read(1 << 20), b""):
                    if total % (128 << 20) == 0:
                        require(shutil.disk_usage(WORK).free > (18 << 30), "disk space low")
                        print("exported", total, flush=True)
                    require(dst.write(b) == len(b), "short write")
                    h.update(b)
                    total += len(b)
                require(p.wait() == 0 and total, "export failed, see export.log")
            except BaseException:
                if p.poll() is None:
                    p.terminate()
                raise
        flush(dst)
    require(start == source(), "proof sources changed")
    data.update(bytes=total, sha256=h.hexdigest(), exporter_exit=p.returncode)
    part.replace(PROOF)
    save(MANIFEST, data)
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    with lock():
        export()
