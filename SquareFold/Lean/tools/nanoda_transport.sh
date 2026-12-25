#!/bin/sh
# Generate an exporter from this exact Lean release with ONE formatting change.
set -eu
cd "$(dirname "$0")/.."
w="$(pwd -P)/../.scratch/nanoda"
mkdir -p "$w"
export TMPDIR="$w"
p=$(lean --print-prefix)
export PATH="$p/bin:$PATH"
gmp=$(brew --prefix gmp)
python3 - "$p/src/lean" "$w/Store.lean" <<'PY'
import hashlib, sys
from pathlib import Path
def read(name, digest):
    data = (Path(sys.argv[1]) / name).read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError("Unexpected Lean source in " + name)
    return data.decode()

basic = read("LeanExport/Basic.lean", "2e839d4ac1ef1992cfe09c489a97928ad8f8eaea3925bc76b511c6bf85e1b8aa")
cli = read("LeanExport.lean", "ec95c53d108c5b014e7a53d6b88a4dbe41dc75c2e55102b2f8211268fcb94cf5")
basic = basic.replace('\nmutual\n', '\n@[extern "square_store_nat"] opaque storeNat (n : @& Nat) : String\n\nmutual\n')
basic = basic.replace('("natVal", s!"{i}")', '("natVal", if i < 2^512 then s!"{i}" else storeNat i)')
cli = cli.replace('def main (args', 'public def main (args')
Path(sys.argv[2]).write_text(basic + "\n" + cli[cli.index("open Lean LeanExport"):])
PY
lean --root="$w" -c "$w/Store.c" "$w/Store.lean"
cc -O3 -I"$gmp/include" -I"$p/include" -c tools/nanoda_nat.c -o "$w/store.o"
leanc -leanshared -Wl,-rpath,"$p/lib/lean" -O3 -o "$w/store" "$w/Store.c" "$w/store.o" "$p/lib/libgmp.a"
cc -O3 -Wall -Wextra -Werror -DRESTORE -I"$gmp/include" -o "$w/restore" tools/nanoda_nat.c "$p/lib/libgmp.a"
shasum -a 256 "$w/store" "$w/restore"
