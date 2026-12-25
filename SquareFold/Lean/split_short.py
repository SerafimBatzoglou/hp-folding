"""Partition a generated ShortRegion proof into a linear import chain.

Run after projected.py with --score, passing the source file and the
destination directory SquareFold. Every check still uses decide +kernel.
"""

from pathlib import Path
import argparse
import re


def split(source, destination, size=200):
    text = source.read_text()
    name = source.stem
    assert re.fullmatch(r"Short\d+W\d+", name)
    namespace = "SquareFold.Circle.Orbit." + name
    header, checks = text.split("theorem part0 :", 1)
    checks, finish = checks.split("theorem covered :", 1)
    blocks = re.split(
        r"(?=^theorem part\d+ :)", "theorem part0 :" + checks, flags=re.M
    )[1:]
    assert "".join(blocks) == "theorem part0 :" + checks
    assert all(
        s.startswith(f"theorem part{i} :") and "decide +kernel" in s
        for i, s in enumerate(blocks)
    )
    assert size > 0 and len(blocks) > 0
    prefix = "public import SquareFold."
    header = header.rstrip()
    assert header.endswith("namespace " + namespace)
    prev = "ShortRegion"
    modules = []
    for start in range(0, len(blocks), size):
        module = f"{name}Part{len(modules):03d}"
        group = blocks[start : start + size]
        stem = header.replace(prefix + "ShortRegion", prefix + prev)
        body = (
            stem
            + "\n\nset_option Elab.async false\n\n"
            + "".join(group)
            + "end "
            + namespace
            + "\n"
        )
        modules.append((module, body))
        prev = module
    body = header.replace(prefix + "ShortRegion", prefix + prev)
    body += "\n\nset_option maxHeartbeats 8000000 in\ntheorem covered :" + finish
    modules.append((name, body))
    for module, body in modules:
        path = destination / (module + ".lean")
        if path.exists() and path.resolve() != source.resolve():
            assert path.read_text() == body, path
    for module, body in modules:
        (destination / (module + ".lean")).write_text(body)
    print(len(blocks), "checks in", len(modules) - 1, "groups")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--size", type=int, default=200)
    args = parser.parse_args()
    split(args.source, args.destination, args.size)
