"""The 126 M and 280 W estimates for the joint clearance lemma."""
from compact_four_supports import DIR, columns, make
import joint_clearance as jc


def generate(dest=DIR):
    scale, tables = columns([[r for band in jc.BANDS for r in jc.rows(band,i)]
                            for i in (0,286)])
    print("scale",scale)
    dep = "JointPrice"
    for label,cols in zip("AB",tables,strict=True):
        assert len(cols) == 114 and len(cols[8]) == 203
        make(label,dep,cols,family="Plane",script="compact_joint_supports",dest=dest)
        dep = "Plane"+label


if __name__ == "__main__":
    generate()
