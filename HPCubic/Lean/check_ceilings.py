"""Compare the ten-residue Lean formula directly to the old SHIFT_DOUBLE audit."""
from pathlib import Path
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CPP = """
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include "sharp_audit.hpp"
int main() {
    static_assert(audit::shift_double && audit::history==3 && audit::sites_max==190);
    for(int i=1; i<=105; ++i) std::cout << audit::ceiling(i) << '\\n';
}
"""


def numbers(command):
    data = subprocess.check_output(command, cwd=HERE, text=True,
                                   env={**os.environ, "LEAN_NUM_THREADS": "2"})
    return [int(line) for line in data.splitlines()]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        exe = Path(tmp) / "compare"
        subprocess.run(["c++", "-x", "c++", "-std=c++17", "-O2", "-DSHIFT_DOUBLE",
                        "-I", str(HERE.parent), "-", "-o", str(exe)],
                       input=CPP, text=True, cwd=HERE, check=True)
        original = numbers([str(exe)])
    lean = numbers(["lake", "env", "lean", "-j2", "--run", "CheckOptimizer.lean", "ceilings"])
    if len(lean) != 105 or lean != original:
        raise RuntimeError((lean, original))
    print("All 105 Lean ceilings match the C++ audit, last positive index",
          max(j for j, value in enumerate(lean, 1) if value))
