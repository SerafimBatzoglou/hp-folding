"""Exercise the scheduler on six real strip links. Only kill our private test group."""
from pathlib import Path
import argparse
import json
import os
import resource
import signal
import subprocess as sp
import sys
import tempfile
import time

from nanoda_export import LEAN, WORK, require, save
from nanoda_run import inventory, Progress, replay


def check(folder):
    proof = folder / "sample.ndjson"
    info, ids, links = inventory(proof, False)
    require(len(links) == 6, "incorrect sample")
    verdict = replay(proof, folder, info, ids, links, 2)
    save(folder / "result.json", verdict)


def test(folder, sample):
    proof = folder / "sample.ndjson"
    if sample:
        proof.symlink_to(sample.resolve())
    else:
        with proof.open("wb") as out:
            sp.run(["lake", "env", "leanexport", "HP3D.StripFlex7Range0", "--",
                    "HP3D.Profile.Runs.Strip.Detour.Library.Flex.W7.span0"],
                   cwd=LEAN, stdout=out, check=True)
    info, _, links = inventory(proof, False)
    require(len(links) == 6, "expected six strip links")
    with sp.Popen([sys.executable, "-B", "-u", __file__, "--child", folder],
                  start_new_session=True) as p:
        while not (folder / "checkpoint.0.json").exists():
            require(p.poll() is None, "pilot exited too early")
            time.sleep(0.2)
        require(p.poll() is None and os.getpgid(p.pid) == p.pid, "wrong process group")
        os.killpg(p.pid, signal.SIGKILL)
        require(p.wait() == -signal.SIGKILL, "failed termination test")
    prior = Progress(folder, info, links)
    require(0 < prior.count < len(prior.done), "no useful recovery boundary")
    print("Forced termination with", prior.count, "durable checks", flush=True)
    check(folder)
    verdict = json.loads((folder / "result.json").read_text())
    require(verdict["previous"] == prior.count and
            verdict["checked_here"] == len(prior.done)-prior.count, "resume coverage")
    verdict["private_test_group_killed"] = True
    save(WORK / "pilot-result.json", verdict)
    print("Pilot passed", verdict["total_checked"], "declarations including", len(links), "links")


if __name__ == "__main__":
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sample", type=Path)
    parser.add_argument("--child", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.child:
        check(args.child)
    else:
        with tempfile.TemporaryDirectory(dir=WORK) as td:
            test(Path(td), args.sample)
