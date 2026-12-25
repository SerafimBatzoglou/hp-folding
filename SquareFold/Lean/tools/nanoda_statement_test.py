"""Positive renaming test and negative tests on the public specification."""

from tempfile import TemporaryDirectory
from pathlib import Path

from nanoda_export import WORK, require, save
from nanoda_statement import STOCK, read, reference


def exercise(directory):
    reference()
    tables = {k: {} for k in ("in", "il", "ie")}
    h, original, _, _ = read(STOCK, tables, True)
    tables["declarations"] = original
    data = STOCK.read_bytes()
    trial = directory / "copy.ndjson"

    def mutated(old, new):
        require(old in data, "test fixture changed")
        trial.write_bytes(data.replace(old, new, 1))
        _, matched, _, _ = read(trial, tables, False)
        return original - matched

    # The first forall in the stock reference has an unused display name.
    label = b'"forallE":{"binderInfo":"default","body":2,"name":9,"type":1}'
    require(
        not mutated(label, label.replace(b'"name":9', b'"name":0'))
        and tables["different_names"] == 1,
        "renaming failed",
    )
    changed = {}
    for field, old, new in [
        ("numerator", 69, 68),
        ("denominator", 200, 201),
        ("rounding", 199, 198),
    ]:
        missing = mutated(f'"natVal":"{old}"'.encode(), f'"natVal":"{new}"'.encode())
        require(
            missing and any(kind == "def" for kind, key in missing), "altered " + field
        )
        changed[field] = sum(missing.values())
    result = dict(statement_sha256=h, binder_renaming_passed=True, rejected=changed)
    save(WORK / "statement-controls.json", result)
    print(result)


if __name__ == "__main__":
    with TemporaryDirectory(dir=WORK) as td:
        exercise(Path(td))
