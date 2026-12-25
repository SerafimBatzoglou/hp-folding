// S80. Independent suffix recurrence, with and without prefix skipping.
#include <algorithm>
#include <cassert>
#include <cstdio>

namespace {
constexpr int N = 1 << 10;
constexpr int impossible = -100;
// Score after the first rung, indexed by the two remaining gap words,
// incoming ray mask and a flag requiring both rays clear at exit.
int fixed_first[N][N][4][2];
int free_first[N][N][2][2];

int solve(int x, int y) {
    auto &f = fixed_first[x][y];
    for (int m=0; m<4; ++m) {
        f[m][1] = (m == 3 ? 0 : impossible);
        if (x == 1 || y == 1) continue;
        const int a = x&1, b = y&1;
        for (int t=0; t<2; ++t) {
            auto take = [&](int p, int q, int mask, int gain) {
                int next = fixed_first[p][q][mask][t];
                if (next >= 0) f[m][t] = std::max(f[m][t], next + gain);
            };
            take(x>>1,y>>1,(!a&&!b) ? 3 : (m|a|(b<<1)),1);
            if ((m&2) && (a || (m&1))) take(x>>1,y>>1,2*b,2);
            if ((m&1) && (b || (m&2))) take(x>>1,y>>1,a,2);
            if (!a && y>=4 && (b || (m&2))) take(x>>1,y>>2,y&2,2);
            if (!b && x>=4 && (a || (m&1))) take(x>>2,y>>1,(x>>1)&1,2);
        }
    }
    auto &r = free_first[x][y];
    for (int m=0; m<2; ++m) for (int t=0; t<2; ++t) {
        r[m][t] = f[3*m][t];
        if (x>1) r[m][t] = std::max(r[m][t],free_first[x>>1][y][m][t]);
        if (y>1) r[m][t] = std::max(r[m][t],free_first[x][y>>1][m][t]);
    }
    return std::max(r[0][1]+r[1][0],r[0][0]+r[1][1]);
}

int length(int x) {
    int k = 0;
    while (x>1) { ++k; x >>= 1; }
    return k;
}
}

int main() {
    int count = 0, directed = 0, tight = 0, equal = 0;
    for (int x=1; x<N; ++x) for (int y=1; y<N; ++y) {
        int p = length(x), q = length(y);
        int a = __builtin_popcount(x)-1, b = __builtin_popcount(y)-1;
        int d = p ? 2*a-(x&1)-((x>>(p-1))&1) : 0;
        int e = 9*solve(x,y)-2*p*q;
        int same = a*b+(p-a)*(q-b);
        ++count;
        assert(14*e >= 9*same);
        tight += same && 14*e == 9*same;
        // S81. For q=1 or 2 a negative adjustment is allowed.
        assert(4*e >= 3*d*q + 6*std::max(0,d-12)*(q-3) + (2*p-18*a)*(q-b));
        if (q>=3) {
            ++directed;
            assert(4*e >= 3*d*q + (2*p-18*a)*(q-b));
            equal += d && 4*e == 3*d*q + (2*p-18*a)*(q-b);
        }
    }
    std::printf("%d pairs, %d positive agreement ties, "
                "%d directed checks, %d ties with D>0\n",count,tight,directed,equal);
}
