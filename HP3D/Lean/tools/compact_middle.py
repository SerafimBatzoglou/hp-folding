"""Cubic certificates common to MIDDLE_GAP and GAP_PRODUCTS."""
from compact_four import model
from compact_paired import prepare, make
from compact_middle_supports import inputs, supports, m


def data(band,scale0,cols):
    polys = model(band,middle=m)
    a = prepare(band,scale0,cols,polys,inputs()[band],m.ss.MORE,m.CUT,m.CAP)
    a.update(module="Slabs",graph="Middle",script="compact_middle",serial=True,bits=144,
             description="MIDDLE_GAP" if band in m.BANDS else "GAP_PRODUCTS")
    return a


if __name__ == "__main__":
    scale0,cs = supports()
    dep = ""
    for label,band,cols in zip("ABCDEFGHI",inputs(),cs,strict=True):
        a = data(band,scale0,cols)
        print(label,a["denom"],a["scale"],a["fee"])
        make(label,"Middle"+label+dep,a)
        dep = f"\npublic import HP3D.CompactSlabs{label}Rest"
