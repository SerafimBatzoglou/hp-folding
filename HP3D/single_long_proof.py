"""Nine periods for the SINGLE_LONG inequality."""
from pathlib import Path

import clean_cone_proof as cone
import single_long

PERIODS = cone.RAYS[:3]+('0121',)+cone.RAYS[3:]
OMIT = cone.DROP | {92, 378}


def project(z):
    a = cone.projected(z)
    a[92] = a[378] = 0
    b = z[2]-z[1]-z[3]
    a[122] = a[408] = z[0]-4*b-z[1]+z[30]
    return a


def intensity(z):
    q = list(cone.weights(z))
    q[1] += 5*z[30]
    q[7] -= z[30]
    q.insert(3, z[30])
    return tuple(q)


def check():
    rows = cone.basis(single_long.ALLOWED, PERIODS, project, intensity, OMIT, four_zeros=True)
    cert = Path(__file__).with_name('single_long_weights.txt')
    cone.verify(rows, cert, 2772)


if __name__ == '__main__':
    check()
