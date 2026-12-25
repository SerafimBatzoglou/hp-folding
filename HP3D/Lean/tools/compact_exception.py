"""Cubic certificates for the small-G exception."""
from compact_four import model
from compact_paired import prepare, make
from compact_exception_supports import inputs, supports, m


def data(band,scale0,cols):
    polys = model(band,middle=m,xmin=m.CUT)
    a = prepare(band,scale0,cols,polys,inputs()[band],m.ss.MORE,m.CUT,m.CAP,m.tests_at)
    a.update(module="Narrow",graph="Except",script="compact_exception",serial=True,bits=144,
             description="the reversed offer-32 test")
    return a


if __name__ == "__main__":
    scale0,cs = supports()
    dep = ""
    for label,band,cols in zip("AB",inputs(),cs,strict=True):
        a = data(band,scale0,cols)
        print(label,a["denom"],a["scale"],a["fee"])
        make(label,"Except"+label+dep,a)
        dep = f"\npublic import HP3D.CompactNarrow{label}Rest"
