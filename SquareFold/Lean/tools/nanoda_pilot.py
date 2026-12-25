"""Compare stock Lean and Nanoda with the transport and resumable scheduler."""

import os
from pathlib import Path
import subprocess as sp
import tempfile
from hashlib import sha256

import nanoda_run as run
from nanoda_export import LEAN, WORK, require, save, digest

MODULE = "SquareFold.Batch28W21Tail000"
PREFIX = "SquareFold.Circle.Orbit.Batch28W21."


def pilot(td):
    root = Path(
        sp.check_output(["lean", "--print-prefix"], cwd=LEAN, text=True).strip()
    )
    env = dict(
        os.environ,
        LEAN_SYSROOT=str(root),
        LEAN_NUM_THREADS="1",
        TMPDIR=str(td),
        PATH=str(root / "bin") + os.pathsep + os.environ["PATH"],
    )
    env["LEAN_PATH"] = sp.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], env=env, text=True, cwd=LEAN
    ).strip()

    def export(exe, target):
        return sp.check_output([exe, MODULE, "--", PREFIX + target], cwd=LEAN, env=env)

    lean = root / "bin/leanexport"
    stock = WORK / "nanoda-0.4.33/target/release/nanoda_bin"
    store = WORK / "store"
    reference = export(lean, "link9")
    packed = export(store, "link9")
    require(packed.count(b',"natVal":"0x') >= 4, "missing large naturals")
    restored = sp.check_output([run.RESTORE], input=packed)
    require(reference == restored, "Lean export mismatch")
    failure = sp.run(
        [run.RESTORE],
        input=packed.replace(b',"natVal":"0x', b',"natVal":"0x!', 1),
        stdout=sp.DEVNULL,
    )
    require(failure.returncode == 5, "malformed hexadecimal input went undetected")
    # Flip one real certificate bit without disturbing JSON or hexadecimal syntax.
    pos = packed.index(b'"', packed.index(b',"natVal":"0x') + len(b',"natVal":"0x')) - 4
    require(packed[pos : pos + 1] == b"b", "unexpected fixture")
    changed = packed[:pos] + b"a" + packed[pos + 1 :]
    invalid = sp.check_output([run.RESTORE], input=changed)
    check = sp.run([stock, run.CFG], input=invalid, capture_output=True)
    require(
        check.returncode != 0 and b"self.def_eq" in check.stderr, "mutated certificate"
    )
    out = sp.check_output([stock, run.CFG], input=restored).decode()
    require(
        "Checked 7537 declarations with no errors" in out
        and all("axiom " + a in out for a in run.AX),
        out,
    )
    print(out, flush=True)
    batch = td / "test.zst"
    batch.write_bytes(
        sp.check_output(
            ["zstd", "-q", "-2", "--single-thread", "-c"], input=export(store, "total0")
        )
    )
    info, ids, links = run.inventory(batch, production=False)
    require(len(links) == 52 and len(ids) == 7818 and info["axioms"] == run.AX, info)
    checked = run.replay(batch, td, info, ids, links, 2)
    require(checked["previous"] == 0 and checked["total_checked"] == len(ids), checked)
    report = dict(
        stock_leaf=PREFIX + "link9",
        bytes=len(reference),
        sha256=sha256(reference).hexdigest(),
        stock_output=out.strip().splitlines(),
        leanexport_sha256=digest(lean),
        stock_sha256=digest(stock),
        store_sha256=digest(store),
        malformed_nat_rejected=True,
        changed_bit_rejected=True,
        batch=PREFIX + "total0",
        replay=checked,
    )
    save(WORK / "pilot.json", report)
    print("Both pilots passed.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        pilot(Path(tmp))
