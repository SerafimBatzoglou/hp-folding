// S127–130. Enumerate marked unit counts as in check_slots.profiles.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>

using namespace std;
using Counts = array<int,4>;
constexpr int limit = 42, missing = 1000000;
int cost[limit+2][limit+2][limit+2];

void enumerate(int q, int x, int k, int y) {
    assert(0 <= q && q <= limit && min({x,k,y}) >= 0);
    vector<Counts> parts;
    for (int f=0; 2*f<=q; ++f)
        for (int c=0; c+2*f<=q; ++c)
            for (int i=0; i+c+2*f<=q; ++i)
                parts.push_back({f,c,i,q-i-c-2*f});
    for (auto &a:cost) for (auto &b:a) for (int &v:b) v=missing;
    long long tested=0;
    for (auto [f,c,i,A]:parts) {
        if (f+c+i>x) continue;
        for (auto [g,d,j,B]:parts) {
            int R=q-f, S=q-g, t=R-i, m=S-j, spare=max(0,y-S);
            for (int z=max(0,f+i+g+j+c+d-q); z<=min(f+i,g+j); ++z) {
                int e=q-f-i-g-j+z;
                int low=max({0,g+j-z-A,f+i-z-B,f+i-z-k});
                for (int h=low; h<=min({f,g,g+j-z,f+i-z}); ++h) {
                    int sx=max(R-x,g+j-z-h), sy=max(S-y,f+i-z-h);
                    int one=max(0,i-z)+max(0,j-z);
                    int two=max(0,z-min(f,g)+h);
                    int rest=i*(g+B)+j*(f+A)+i*j;
                    // n,w count fully marked doubles with long entry.
                    for (int n=max(0,d-A); n<=f; ++n) {
                        for (int w=max(0,c-B); w<=g; ++w) {
                            ++tested;
                            int stops=min({f+c-n,g+d-w,t+c-e,m+d-e});
                            if (h==f && h==g && g>0 && A+B+c+d==0)
                                stops=min(stops,h-1);
                            int second=f*g+A*m+(f+c)*B+n*d+c*w;
                            int keep=max(0,second-e-min({stops,f-n,g-w}));
                            int base=max(R*S-c*j-d*i-R-S,
                                         t*m-e-stops+max(one+two,rest-R-S));
                            int old=base+keep+2*z+one;
                            int alt=R*S-c*j-d*i+second+sx*j+sy*i-2*(R+S)+2*z;
                            int &v=cost[q-max(f,g)][A+n][B+w];
                            v=min(v,max(old,alt)+max(0,n*spare-n-spare));
                        }
                    }
                }
            }
        }
    }
    // Discard dominated triples of incidence and long-entry capacities.
    cout << tested;
    for (int v=q; v>=0; --v) for (int i=q; i>=0; --i) for (int j=q; j>=0; --j) {
        int &b=cost[v][i][j];
        int hi=min({cost[v+1][i][j],cost[v][i+1][j],cost[v][i][j+1]});
        if (hi>b) cout << ' ' << b << ' ' << v << ' ' << i << ' ' << j;
        else b=hi;
    }
    cout << endl;
}

int main() {
    int q,x,k,y;
    while (cin >> q >> x >> k >> y) enumerate(q,x,k,y);
}
