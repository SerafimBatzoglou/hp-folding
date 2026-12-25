"""Exercise the split schedule on a small stock export, including a bad tail proof."""

import json
import os
from pathlib import Path
import resource
import subprocess as sp
from tempfile import TemporaryDirectory

from nanoda_export import LEAN, WORK, digest, require, save
from nanoda_run import BIN, CFG, inventory, Progress, replay
from nanoda_tail import deliver, reply, write_plan, TOOL
from nanoda_test import fails


def test(d):
    root = Path(
        sp.check_output(["lean", "--print-prefix"], cwd=LEAN, text=True).strip()
    )
    env = dict(
        os.environ,
        LEAN_PATH=str(d),
        LEAN_SYSROOT=str(root),
        TMPDIR=str(d),
        PATH=str(root / "bin") + os.pathsep + os.environ["PATH"],
    )
    (d / "Split.lean").write_text(
        "theorem first : (0 : Nat) = 0 := rfl\ntheorem last : (0 : Nat) = 0 := first\n"
    )
    sp.run(
        ["lean", "-j1", "-o", "Split.olean", "Split.lean"], cwd=d, env=env, check=True
    )
    head = d / "head"
    allfile = d / "all"
    args = ["leanexport", "Split", "--", "first"]
    head.write_bytes(sp.check_output(args, cwd=d, env=env))
    allfile.write_bytes(sp.check_output(args + ["last"], cwd=d, env=env))
    initial, first_ids, links = inventory(head, False)
    replay(head, d, initial, first_ids, links, 1)
    prefix = Progress(d, initial, links)
    info, ids, _ = inventory(allfile, False)
    n = len(first_ids)
    require(ids[:-1] == first_ids and prefix.count == n, "fixture order")
    plan = d / "tail-plan"
    bits = bytearray(len(ids))
    write_plan(plan, ids, prefix.done, bits)

    def run(file, attempt):
        folder = d / attempt
        folder.mkdir()
        t = Progress(folder, inventory(file, False)[0], [])
        with (folder / "log").open("wb") as log, sp.Popen(
            [BIN, CFG, plan, "1"], stdin=sp.PIPE, stdout=sp.PIPE, stderr=log
        ) as p:
            try:
                deliver(
                    p,
                    file,
                    head,
                    head.stat().st_size,
                    file.stat().st_size,
                    digest(file),
                )
                reply(p, t, len(ids), 1, n)
            finally:
                if p.poll() is None:
                    p.kill()
        require(t.done == bytearray(n) + b"\1", "tail coverage")

    run(allfile, "valid")
    missing = prefix.done.copy()
    missing[-1] = 0
    fails(lambda: write_plan(plan, ids, missing, bits), "incomplete prefix")
    bits[0] = 1
    fails(lambda: write_plan(plan, ids, prefix.done, bits), "invalid tail bits")
    broken = d / "changed"
    broken.write_bytes(b" " + allfile.read_bytes())
    fails(lambda: run(broken, "wrong-bytes"), "prefix bytes differ")
    start, final = allfile.read_bytes().rstrip().rsplit(b"\n", 1)
    obj = json.loads(final)
    obj["thm"]["value"] = obj["thm"]["type"]
    broken.write_bytes(
        start + b"\n" + json.dumps(obj, separators=(",", ":")).encode() + b"\n"
    )
    fails(lambda: run(broken, "bad-proof"), "Nanoda stopped")
    require(b"self.def_eq" in (d / "bad-proof/log").read_bytes(), "wrong rejection")
    bad = bytearray(plan.read_bytes())
    bad[-1] = 1
    plan.write_bytes(bad)
    fails(lambda: run(allfile, "omitted"), "plan mismatch")
    result = dict(
        prefix=n,
        remaining=1,
        controller_sha256=digest(TOOL),
        binary_sha256=digest(BIN),
        rejected=[
            "incomplete prefix",
            "overlap",
            "different prefix bytes",
            "ill-typed final proof",
            "omitted final check",
        ],
    )
    save(WORK / "split-controls.json", result)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    with TemporaryDirectory(dir=WORK) as tmp:
        test(Path(tmp))
