"""Orthographic plots of the cubic walks, with an analytic depth buffer. Requires NumPy."""
from itertools import pairwise
from math import cos, sin, radians
from struct import pack
from zlib import crc32, compress
import numpy as np

from folds import HOME, examples

# Horizontal direction, elevation, and whether to view from below the strip.
VIEWS = {"basic": (68, 32, False), "exchange": (68, 32, False), "strip": (45, 64, True)}
H, P = (0, 123, 121), (202, 218, 234)
CHAIN, EMPHASIS = (104, 124, 146), (22, 57, 96)
CONTACT, OTHER = (239, 106, 23), (231, 168, 106)


def project(points, view):
    a, b, below = view
    a, b = radians(a), radians(b)
    side = -1 if below else 1
    x, y, z = np.array(points).T
    front = sin(a)*x - cos(a)*y
    return np.array([cos(a)*x + sin(a)*y, side*(cos(b)*z - sin(b)*front),
                     side*(cos(b)*front + sin(b)*z)]).T


def png(path, pixels):
    def chunk(tag, data):
        return pack(">I", len(data)) + tag + data + pack(">I", crc32(tag+data))
    h, w, _ = pixels.shape
    raw = b"".join(b"\0"+row.tobytes() for row in pixels)
    header = pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0)
    path.write_bytes(b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", header) +
                     chunk(b"IDAT", compress(raw, 9)) + chunk(b"IEND", b""))


class Plot:
    def __init__(self, width, height):
        self.depth = np.full((height, width), -np.inf, np.float32)
        self.rgb = np.full((height, width, 3), 255, np.uint8)

    def primitive(self, p, radius, color, q=None):
        """Ray intersection with a ball at p or a finite cylinder from p to q."""
        end = p if q is None else q
        x0, y0 = np.floor(np.minimum(p, end)[:2]-radius).astype(int)
        x1, y1 = np.ceil(np.maximum(p, end)[:2]+radius).astype(int)
        depth = self.depth[y0:y1, x0:x1]
        pixels = self.rgb[y0:y1, x0:x1]
        x = (np.arange(x0, x1, dtype=np.float32)+0.5-p[0])/radius
        y = (np.arange(y0, y1, dtype=np.float32)[:, None]+0.5-p[1])/radius
        if q is None:
            sq = 1-x*x-y*y
            nx, ny, nz = x, y, np.sqrt(np.maximum(0, sq))
            z = nz
            visible = sq >= 0
        else:
            dx, dy, dz = (q-p)/radius
            length = np.hypot(dx, dy)
            ux, uy = dx/length, dy/length
            cos_b = length/np.hypot(length, dz)
            sin_b = cos_b*dz/length
            transverse = uy*x-ux*y
            along = ux*x+uy*y
            height = np.sqrt(np.maximum(0, 1-transverse**2))
            axis = along + sin_b*height
            visible = (abs(transverse) <= 1) & (axis >= 0) & (axis <= length)
            nx = uy*transverse-ux*sin_b*height
            ny = -ux*transverse-uy*sin_b*height
            nz = cos_b*height
            z = nz+axis*dz/length
        d = p[2]+z*radius
        visible &= d > depth
        depth[visible] = d[visible]
        # A soft key from the upper left, white highlights and a cool rim.
        key = -.43*nx+.65*ny+.625*nz
        diffuse = .54+.49*np.maximum(0, key)+.08*ny+.10*nz
        spec = 95*np.maximum(0, -.239*nx+.361*ny+.902*nz)**36
        light = spec+42*(1-nz)**3+9*np.maximum(0, nx-ny)
        if q is not None:
            diffuse *= .78+.22*np.minimum(1, np.minimum(axis, length-axis)/4)
        for i, channel in enumerate(color):
            pixels[...,i][visible] = np.clip(diffuse*channel+light, 0, 255)[visible]


def plot(name, item, width, target, all_contacts=True):
    is_strip = name == "strip"
    height = round(width/(2.08 if is_strip else 1.22))
    pts = project(item["points"], VIEWS[name])
    pts -= (pts.max(0)+pts.min(0))/2
    scale = min((width*2)/(np.ptp(pts[:,0])+.54), (height*2)/(np.ptp(pts[:,1])+.54))
    pts = pts*scale + [width, height, 0]
    scene = Plot(2*width, 2*height)
    for i, j in item["contacts"]:
        main = not is_strip or 2 <= i < j <= 14
        if not main and not all_contacts:
            continue
        r = (.034 if main else .021)*scale
        for a, b in ((.20, .34), (.43, .57), (.66, .80)):
            delta = pts[j]-pts[i]
            p, q = pts[i]+a*delta, pts[i]+b*delta
            color = CONTACT if main else OTHER
            scene.primitive(p, r, color, q)
            for end in (p, q):
                scene.primitive(end, r, color)
    for i, (p, q) in enumerate(pairwise(pts)):
        focus = is_strip and 2 <= i < 14
        scene.primitive(p, (.052 if not is_strip or focus else .041)*scale,
                        EMPHASIS if focus else CHAIN if is_strip else (73, 93, 120), q)
    labels = []
    for i, (res, p) in enumerate(zip(item["word"], pts)):
        radius = (.159 if is_strip else .204) if res == "H" else (.111 if is_strip else .133)
        scene.primitive(p, radius*scale, H if res == "H" else P)
        if is_strip and i in (0, 61):
            labels.append(rf"\coordinate (end{i}) at ({p[0]/(width*2):.6f},{p[1]/(height*2):.6f});")
        elif not is_strip and res == "H":
            labels.append(rf"\node at ({p[0]/(width*2):.6f},{p[1]/(height*2):.6f}) {{{i}}};")
    rgb = scene.rgb.reshape(height, 2, width, 2, 3)
    rgb = ((rgb.sum(axis=(1,3), dtype=np.uint16)+2)//4).astype(np.uint8)
    png(target/(name+".png"), rgb[::-1])
    if labels:
        (target/(name+".tex")).write_text("\n".join(labels)+"\n")


if __name__ == "__main__":
    for key, data in examples().items():
        plot(key, data, 2600 if key == "strip" else 1250, HOME/"figures")
