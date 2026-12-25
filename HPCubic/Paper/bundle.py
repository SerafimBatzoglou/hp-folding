"""Build a deterministic source distribution without caches or search runs."""
from hashlib import sha256
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

ROOT = Path(__file__).resolve().parent.parent
PAPER, LEAN = ROOT/"Paper", ROOT/"Lean"


def sources():
    yield from PAPER.glob("*.tex")
    yield from PAPER.glob("*.py")
    yield from PAPER.glob("*.lean")
    for f in ("menu.txt","paths.txt","README.md","Makefile",".gitignore","output/pdf/cubic.pdf"):
        yield PAPER/f
    for stem in ("basic", "exchange", "strip"):
        for ext in ("png", "tex"):
            yield PAPER/"figures"/f"{stem}.{ext}"
    for f in ("folds.json", "folds.html"):
        yield PAPER/"figures"/f
    for f in ("CubicHP.lean","TrialReplay.lean","Audit.lean","CheckStatement.lean",
              "CheckPacked.lean","CheckElastic.lean","ReplayTheorem.lean","NANODA_RESULT.json",
              "lake-manifest.json","lakefile.toml","lean-toolchain",".gitignore"):
        yield LEAN/f
    for f in ("Expected.lean","audit.py","nanoda.json","nanoda_build.sh","nanoda_check.rs",
              "nanoda_export.py","nanoda_run.py","nanoda_test.py","status.py"):
        yield LEAN/"nanoda"/f
    lib = list((LEAN/"CubicHP").rglob("*.lean"))
    if len(lib) != 559:
        raise ValueError("Unexpected count of local Lean modules")
    yield from lib


def contents():
    files = {}
    for p in sorted(sources()):
        name = p.relative_to(ROOT).as_posix()
        if p.is_symlink() or name in files or not p.is_file():
            raise ValueError(name)
        files[name] = p.read_bytes()
    files["SHA256SUMS"] = "".join(f"{sha256(data).hexdigest()}  {name}\n"
                                  for name,data in files.items()).encode()
    return files


def main():
    dst = PAPER/"output/cubic-proof.zip"
    files = contents()
    tmp = PAPER/"tmp/cubic-proof.partial"
    with ZipFile(tmp,"w",ZIP_DEFLATED,compresslevel=9) as z:
        for name,data in files.items():
            entry = ZipInfo("HPCubic/"+name, (2026,12,21,0,0,0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            z.writestr(entry,data,compress_type=ZIP_DEFLATED,compresslevel=9)
    with ZipFile(tmp) as z:
        for name,data in files.items():
            if z.read("HPCubic/"+name) != data:
                raise ValueError(name)
    tmp.replace(dst)
    print(f"Verified {len(files)} entries, {dst.stat().st_size:,} compressed bytes")
    print(sha256(dst.read_bytes()).hexdigest(), dst.name)


if __name__ == "__main__":
    main()
