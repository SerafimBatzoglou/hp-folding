// No row compression or folding routines. Test the consequences directly
// on one representative per rotation, using a cut fixed at each column.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
using namespace std;

constexpr int Max = 24;
static int a[Max+1], n, colors;
static int64_t sizes, unbalanced, strong, equality, capped;
static int optimum(bool weighted) {
    // An interval is specified by its first index i modulo n and span k.
    // A nonempty solution either skips i or matches it at some j. To keep
    // time quadratic, remember the best choice of the last endpoint j
    // as k increases while i stays fixed.
    int dp[Max][Max+1] = {}, end[Max] = {};
    for (int k=2; k<=n; ++k) {
        for (int i=0; i<n; ++i) {
            int j = (i+k-1)%n, l = (i+1)%n;
            int p = a[i+1], q = a[j+1];
            if ((!p) != (!q)) {
                int weight = (!weighted ? 1 : 2+p+q);
                end[i] = max(end[i], weight + dp[l][k-2]);
            }
            dp[i][k] = max(end[i], dp[l][k-1]);
        }
    }
    int ans = 0;
    for (int i=0; i<n; ++i) ans = max(ans, dp[i][n]);
    return ans;
}

static void check() {
    ++sizes;
    int x=0, l=0, s=0;
    for (int i=1; i<=n; ++i) {
        if (!a[i]) ++x;
        if (a[i]==1) ++l;
        if (a[i]==2) ++s;
    }
    int b = l+s, y = l+2*s;
    if (!b || !x || (colors==2 && x<b)) return;
    int h = optimum(colors==3);
    if (colors==2 && b>1) assert(2*x*h>2*x*b-b*b+b);
    if (colors==2 && x>b && h<=x/2) assert(2*(x+1)*(b-h)<=b*(b-1));
    if (x>b) {
        int rhs = (colors==2 ? 2*x*b-b*b+b :
                   2*x*(3*b+s)-4*b*b+l*l+3*b);
        assert(2*x*h >= rhs + (colors==3 ? s : 0));
        if (colors==3) {
            int f = optimum(false);
            if (f<=x/2) {
                int q = 2*x*(3*b+s) - 4*b*b + l*l;
                assert(2*x*h >= q + 12*b - 8*f - 2*l);
                assert(2*x*h >= q + 3*(3*b-2*f) + s);
                ++capped;
            }
        }
        ++unbalanced;
        equality += (2*x*h==rhs);
    }
    if (colors==3 && x!=y) {
        int m=min(x,y), g=(6*m+13)/8;
        assert((h+1)/2 >= min(g,y));
        if (x<y && x%2==0) assert(2*h>3*x+4);
        ++strong;
    }
}

static void necklace(int i, int period) {
    if (i>n) {
        if (n%period==0) check();
        return;
    }
    a[i]=a[i-period];
    necklace(i+1,period);
    for (int col=a[i-period]+1; col<colors; ++col) {
        a[i]=col;
        necklace(i+1,i);
    }
}

int main() {
    for (colors=2; colors<=3; ++colors) {
        sizes=unbalanced=strong=equality=capped=0;
        for (n=1; n <= (colors==2 ? 22 : 16); ++n) necklace(1,1);
        cout << "colors " << colors << " necklaces " << sizes
             << " A>B checks " << unbalanced << " equalities " << equality
             << " unequal physical counts " << strong
             << " weighted run cap " << capped << endl;
    }
}
