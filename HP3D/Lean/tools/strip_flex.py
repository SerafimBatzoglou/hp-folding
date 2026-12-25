"""Generate and independently check a binary candidate from the original data.

Run from HP3D with PYTHONPATH=. and Python 3.13. Each successful run writes a
proof and the tags for kernel replay in the specified scratch directory. The
optional --trim switch also produces compact and compact_tags.
"""

from argparse import ArgumentParser
from hashlib import file_digest, sha256
from pathlib import Path
import shutil
import struct
import subprocess

import strip_burst
import strip_flex_menu
import strip_flex_physical
from joint_prefix import EXTENDED, forward

EXPECTED = {
    (1, 1): "7bca1ef78232d265873119d8577a4fa8ca080cbb8de24d6f3fc8961ddf2cc9bc",
    (2, 1): "131bc6b595531785a9a4d66bbd568bc88019f975c0923bcb36e9f663acec2613",
    (5, 1): "4b20b038f61d82a5e8a66b4da9682e053534c20e22eba79083c568746fc11d1c",
    (6, 1): "08c4932c26ef5facb37943708671dbb58c3667ba4addd7fe29ebf1effede6906",
    (7, 2): "1c553f3a0e01fbf8a77ca8c954ce05e145344fa85f062164c7b4872b1893b7ff",
    (19, 2): "27352a3481e0a2c927f564484f4d5b2361ff60a10cd9ca142461102544d78cea",
    (20, 1): "0c122a2968323c6dfae20c4bb81bb9fc097dec574d4a320183f80e3d3dd1ae74",
}
TRIMMED = {
    (1, 1): "b69308c8289e496616478ed1f20b18e0ce6d2a4441e4240cacda8d3e4ecb5edc",
    (2, 1): "aa736ad16413f04d4cac7c1f303c84c99dae713fbcd1dd55676d64528204a7b2",
    (5, 1): "7797d4a05f4e0a1d36b40f0de2a6f5627d46b9a799fa3b3a14288a76e87653d2",
    (6, 1): "da91fc56e2ac3287794ef54b69adef2df936f1554949d65f28980666245575da",
    (19, 2): "d8d0a3dee129580024a4ae21692588a1ae337e4baf771722fac0bfc411382194",
    (20, 1): "acbbd9624b345c813e36e66c868cbb4c6d113c3106ce5da1518f5524c0e9e1eb",
}


def build(folder):
    for src in ("strip_flex", "check_strip_flex"):
        subprocess.run(["clang++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                        Path(__file__).with_name(src+".cpp"), "-o", folder/src], check=True)


def audit(folder, proof, tags):
    cmd = [folder/"check_strip_flex", folder/"geometry", folder/"physical"]
    subprocess.run([*cmd, proof, "512", tags], check=True)
    # The first fork pays two stops. It can have redundant deposits.
    # Independently change a backward reference, the selector, all fees
    # and the mark that distinguishes a pilot from a complete proof.
    with proof.open("rb") as f:
        _, a, b, n = struct.unpack("<QiiH", f.read(18))
        assert a < 0 and b < 0 and n > 0
        poor = b"".join(struct.pack("<Qh", k, -32768)
                        for k, _ in struct.iter_unpack("<Qh", f.read(10*n)))
    bad = folder/"mutation"
    try:
        shutil.copyfile(proof, bad)
        for offset, change, reason in [
            (8, struct.pack("<i", 0), "cycle"),
            (18, struct.pack("<Q", 397), "selector"),
            (18, poor, "unpaid child"),
            (proof.stat().st_size-4*(256*175+257), struct.pack("<i", 255),
             "incomplete roots"),
        ]:
            with bad.open("r+b") as f:
                f.seek(offset)
                keep = f.read(len(change))
                f.seek(offset)
                f.write(change)
            result = subprocess.run([*cmd, bad], capture_output=True, text=True)
            if result.returncode != 1 or reason not in result.stderr:
                raise RuntimeError((offset, reason, result))
            print(result.stderr.strip(), flush=True)
            with bad.open("r+b") as f:
                f.seek(offset)
                f.write(keep)
    finally:
        bad.unlink(missing_ok=True)


def digest_of(path):
    with path.open("rb") as f:
        return file_digest(f, sha256).hexdigest()


def trim(folder, q, passes, stdin):
    path = folder/"compact"
    subprocess.run([folder/"strip_flex", "--trim", folder/"moves", folder/"proof",
                    path, "12"], input=stdin, text=True, check=True)
    val = digest_of(path)
    print("trimmed", val, flush=True)
    if (q, passes) in TRIMMED:
        assert TRIMMED[q, passes] == val
    audit(folder, path, folder/"compact_tags")


def generate(folder, q, passes, reduce=False, resume=None):
    path = folder/"proof"
    if resume:
        if (q, passes) != (1, 1) or path.exists() or path.is_symlink():
            raise ValueError("Resume requires STEEP, one pass and a new directory")
        old, number = resume
        if not Path(old).is_file() or not 1 <= int(number) <= 100000000:
            raise ValueError("Expected the previous proof and a completed record count")
    folder.mkdir(parents=True, exist_ok=True)
    build(folder)
    strip_burst.model(folder/"geometry")
    strip_flex_menu.emit(folder/"geometry", folder/"moves")
    strip_flex_physical.make(folder/"geometry", folder/"physical")
    prices = "steep_prices.txt" if q == 1 else "plain_prices.txt"
    stdin = "\n".join(forward(EXTENDED, steep=True, offset_file=prices))
    limit = "200000000" if q == 1 else "64000000"
    if resume:
        cmd = ["--resume-steep", folder/"moves", old, number, "256", limit, path]
    else:
        cmd = [folder/"moves", str(q), "64", limit, str(passes), "256", path]
    subprocess.run([folder/"strip_flex", *cmd], input=stdin, text=True, check=True)
    val = digest_of(path)
    print(val, flush=True)
    expected = EXPECTED.get((q, passes))
    if expected is not None:
        assert expected == val
    audit(folder, path, folder/"tags")
    if reduce:
        trim(folder, q, passes, stdin)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    parser = ArgumentParser()
    parser.add_argument("directory", type=Path)
    parser.add_argument("plan", type=int)
    parser.add_argument("passes", type=int)
    parser.add_argument("--trim", action="store_true")
    parser.add_argument("--resume-steep", nargs=2, metavar=("PREVIOUS", "RECORDS"))
    args = parser.parse_args()
    generate(args.directory.resolve(), args.plan, args.passes, args.trim, args.resume_steep)
