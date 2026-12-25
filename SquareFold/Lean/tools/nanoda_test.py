"""Forced termination, resume and rejection tests on throwaway exports."""

from pathlib import Path
import json
import os
import resource
import signal
import subprocess as sp
import sys
import tempfile

from nanoda_export import LEAN, WORK, digest, require, save
import nanoda_run as run


def inputs(p):
    return run.inventory(p, production=False)


def crash(folder):
    # The child is its own session leader. Kill it and its checker after the
    # second forced checkpoint. No simulated successes or fake flags.
    require(os.getpid() == os.getpgrp(), "test must be in a private process group")
    proof = folder / "good"
    info, ids, links = inputs(proof)
    require(len(ids) >= 6, "test export too small")
    base = run.Progress

    class TestProgress(base):
        def record(self, i):
            super().record(i)
            if self.count in (1, 3):
                self.commit()
            if self.count == 4:
                os.killpg(os.getpgrp(), signal.SIGKILL)

    run.Progress = TestProgress
    run.replay(proof, folder, info, ids, links, 1)
    raise RuntimeError("kill test not reached")


def fails(call, msg):
    try:
        call()
    except (ValueError, RuntimeError) as e:
        require(msg in str(e), e)
        return
    raise ValueError("unexpected acceptance: " + msg)


def test(td):
    root = Path(
        sp.check_output(["lean", "--print-prefix"], cwd=LEAN, text=True).strip()
    )
    env = dict(
        os.environ,
        LEAN_PATH=str(td),
        LEAN_SYSROOT=str(root),
        TMPDIR=str(td),
        PATH=str(root / "bin") + os.pathsep + os.environ["PATH"],
    )

    def export(module, source, name):
        (td / (module + ".lean")).write_text(source)
        sp.run(
            ["lean", "-j1", "-o", module + ".olean", module + ".lean"],
            cwd=td,
            env=env,
            check=True,
        )
        return sp.check_output(["leanexport", module, "--", name], cwd=td, env=env)

    good = export("Pilot", "theorem pilot : (0 : Nat) = 0 := rfl\n", "pilot")
    extra = export(
        "Extra", "axiom forbidden : False\ntheorem trap : False := forbidden\n", "trap"
    )
    begin, last = good.rstrip().rsplit(b"\n", 1)
    end = json.loads(last)
    end["thm"]["value"] = end["thm"]["type"]
    bad = begin + b"\n" + json.dumps(end, separators=(",", ":")).encode() + b"\n"
    (td / "good").write_bytes(good)

    stock = WORK / "nanoda-0.4.33/target/release/nanoda_bin"
    for label, data, error in [
        ("good", good, b""),
        ("bad", bad, b"self.def_eq"),
        ("extra", extra, b"unpermitted axiom"),
    ]:
        d = td / ("test-" + label)
        d.mkdir()
        path = d / "tiny"
        path.write_bytes(data)
        r = sp.run([stock, run.CFG], cwd=d, input=data, capture_output=True)
        if not error:
            require(r.returncode == 0, r.stderr)
            continue
        require(r.returncode != 0 and error in r.stdout + r.stderr, r.stderr)
        fails(lambda: run.replay(path, d, *inputs(path), 1), "Nanoda")
        require(error in (d / "checker.log").read_bytes(), "wrong rejection")
        require(not (d / "accepted.json").exists(), "false acceptance")

    c = sp.run([sys.executable, "-B", __file__, "--child", td], start_new_session=True)
    require(c.returncode == -signal.SIGKILL, "crash test failed")
    proof = td / "good"
    info, ids, links = inputs(proof)
    p = run.Progress(td, info, links)
    require(p.count == 3 and p.generation == 2, "not at last durable checkpoint")
    bad_info = inputs(td / "test-bad/tiny")[0]
    fails(lambda: run.Progress(td, bad_info, []), "proof or checker changed")
    # Orphaned temporary file from an interrupted replacement must be ignored.
    (td / "checkpoint.1.json.tmp").write_bytes(b"{")
    result = run.replay(proof, td, info, ids, links, 2)
    require(result["previous"] == 3 and result["checked_here"] == len(ids) - 3, result)
    require(result["total_checked"] == len(ids), result)

    # The full environment has to match even when all entries are cached.
    fails(lambda: run.replay(proof, td, info, ids[::-1], links, 1), "schedule failure")
    corrupt = td / "checkpoint.1.json"
    changed = json.loads(corrupt.read_text())
    changed["checked"] -= 1
    corrupt.write_text(json.dumps(changed))
    fails(lambda: run.Progress(td, info, links), "damaged checkpoint")
    report = dict(
        driver_sha256=digest(run.BIN),
        stock_sha256=digest(stock),
        test_declarations=len(ids),
        survived_kill=3,
        verified_after_restart=len(ids) - 3,
        rejected=[
            "invalid proof",
            "extra axiom",
            "changed export",
            "reordered plan",
            "damaged checkpoint",
        ],
    )
    if sys.platform == "darwin":
        with sp.Popen(["/bin/sleep", "1"]) as child:
            run.guard(child, 1 << 30)
            fails(lambda: run.guard(child, 0), "checker footprint")
            require(child.wait() == 0, "guard control")
            run.guard(child, 0)
        report["footprint_threshold_tested"] = True
    save(WORK / "controls.json", report)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    if len(sys.argv) == 3 and sys.argv[1] == "--child":
        crash(Path(sys.argv[2]))
    else:
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            test(Path(tmp))
