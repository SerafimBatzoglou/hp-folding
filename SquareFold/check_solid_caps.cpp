// S125, corrected at S144. Finite range of the density proof, in integers. See SOLID_CAPS.md.
#include <algorithm>
#include <cassert>
#include <cstdio>

using namespace std;

int sq(int a) { return a*a; }

int marks(int e, int c, int t) {
    if (!e) return 0;
    return max(0, e*(2*c+t-3*min(e,2))-2*min(2,e)*max(0,c-t-2));
}

long long lists, blocks, profiles;
int least = 100000;

void check(int m, int d, int seam, int x, int y) {
    int n=m+d, h=n+m;
    int cap=2*m + (d==0 ? 0 : 1+(m%4!=2 || seam));
    int g=(3*cap+7)/8;
    int A=n-x, B=m-y, w=x+y, S=3*A*B-n*B-m*A;
    assert(3*A*(B-seam)>=n*(B-seam)+m*A);
    ++lists;
    for (int b=1; b<=11; ++b) {
        int base=3*n*m+S-2*h*(g-1)+2*h-3*w-2*b;
        if (base-6*b-12-42*b-66-(b*b+1)/2+max(0,(b-4)*m-6*b-2*d)>0) continue;
        for (int u=max(2,b); u<=min(2*m,h-w+b); ++u) {
            int T=u-b;
            int H=u+2*b<2*m ? w-9+(min(x,y)>=3?4:2)*(T>0) : -6*b-12;
            int Z=sq(max(0,u-7*b-8));
            Z=b<=2?Z/2*2:max(0,Z-b*b);
            int low=base+H-6*u;
            ++blocks;
            if (2*low+Z>0) continue;
            for (int a=max({0,(T-b+1)/2,T-B}); a<=min({T,(T+b)/2,A}); ++a) {
                int v=T-a, s=a-v;
                int D=min(x,A-a)+min(y,B-v);
                int M=marks(b-s,B,v)+marks(b+s,A,a);
                int margin=2*(low+w-D)+M+Z;
                assert(margin>0);
                least=min(least,margin);
                ++profiles;
            }
        }
    }
}

int main() {
    for (int m=26; m<208; ++m)
        for (int d=0; d<8; ++d)
            for (int seam=0; seam<=int(d>0 && m%4==2); ++seam)
                for (int x=0; 2*x<m+d; ++x)
                    for (int y=0; y<=m*(m+d-2*x)/(2*(m+d)-3*x)-seam; ++y)
                        check(m,d,seam,x,y);
    printf("%lld short profiles, %lld block profiles, %lld refined profiles, "
           "minimum refined margin %d\n",lists,blocks,profiles,least);
}
