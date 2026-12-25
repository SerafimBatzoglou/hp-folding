// Exact product estimate on two distributions of parity-run profiles.
// This is a finite covering proof of a real inequality. See RUN_GROUPS.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;

using I = int64_t;
using Wide = __int128;
constexpr int base = 4000;
int rate;  // units of 1/1000
I visited;
struct Box {
    // x0,x1,y0,y1, then their corresponding long-gap counts
    array<int, 8> lo, hi;
};

int lower6(const Box& box, int i, int j) {
    int x = box.lo[i], y = box.lo[j], q = min(x,y);
    int a = box.lo[i+4], b = box.lo[j+4];
    int A = box.hi[i+4], B = box.hi[j+4];
    int sx = max(0, x-A), sy = max(0, y-B);
    return max({
        3 * min(2*x+a, 2*y+b),
        4 * min(2*x+a-B, 2*y+b-A),
        6 * (2*q-A-B),
        6 * (q-A) + 3 * min(q, 2*sy),
        6 * (q-B) + 3 * min(q, 2*sx),
        6 * min(x+a, sy),
        6 * min(y+b, sx)
    });
}

bool proved(const Box& box) {
    I f[2][2];
    for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) {
        f[i][j] = 1000LL * lower6(box, i, j+2);
        if (f[i][j] < 6LL*rate*min(box.hi[i], box.hi[j+2])) return false;
    }
    I x = box.hi[0], X = box.hi[1], y = box.hi[2], Y = box.hi[3];
    assert(x <= X && y <= Y);
    I u = X-x, v = Y-y;
    if (!u && y < x && x < Y) {
        for (int i = 0; i < 2; ++i)
            if ((Y-x)*f[i][0] + (x-y)*f[i][1] < 6*rate*x*v) return false;
    }
    if (!v && x < y && y < X) {
        for (int j = 0; j < 2; ++j)
            if ((X-y)*f[0][j] + (y-x)*f[1][j] < 6*rate*y*u) return false;
    }
    if (!u || !v) return true;
    I l = max(x,y), h = min(X,Y);
    if (l > h) return true;
    // On the common-mean segment test the quadratic by homogenization.
    auto evaluate = [&](I m, I n) {
        return (X-m)*((Y-n)*f[0][0]+(n-y)*f[0][1])
             + (m-x)*((Y-n)*f[1][0]+(n-y)*f[1][1]) - 6*rate*m*u*v;
    };
    I a = evaluate(l,l), c = evaluate(h,h), d = evaluate(l,h)+evaluate(h,l);
    return a >= 0 && c >= 0 && (d >= 0 || Wide(4)*a*c >= Wide(d)*d);
}

void visit(Box box) {
    ++visited;
    auto& l = box.lo;
    auto& h = box.hi;
    for (int i = 0; i < 4; ++i) l[i] = max(l[i],l[i+4]);
    l[3] = max(l[3],l[2]);
    // Each low length is at most the other distribution's high length.
    l[1] = max(l[1],l[2]);
    h[2] = min({h[2],h[3],h[1]});
    for (int i = 0; i < 4; ++i) {
        h[i+4] = min(h[i+4],h[i]);
        if (l[i] > h[i] || l[i+4] > h[i+4]) return;
    }
    if (proved(box)) return;
    int idx = -1, width = 0;
    for (int i = 0; i < 8; ++i) {
        int w = (h[i]-l[i]) * (i < 4 ? 4 : 1);
        if (h[i]-l[i] > 1 && w > width) {
            width = w;
            idx = i;
        }
    }
    if (idx < 0) {
        cerr << "Unproved unit box\n";
        exit(1);
    }
    Box child = box;
    int middle = (h[idx]+l[idx])/2;
    child.hi[idx] = middle;
    l[idx] = middle;
    visit(child);
    visit(box);
}

void prove(int quarter, int per_thousand) {
    visited = 0;
    rate = per_thousand;
    int u = base*quarter/4;
    visit({{base,base,base,base,0,0,0,0},{base,u,u,u,base,u,u,u}});
    cout << quarter << "/4 " << rate << "/1000 " << visited << " boxes" << endl;
}

int main() {
    prove(17,750);
    prove(16,765);
    prove(15,780);
    prove(14,800);
    prove(12,840);
}
