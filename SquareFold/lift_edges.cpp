// S127–130. Independent edge enumeration from replay_slots.directions.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>

using namespace std;

void edges(int q, int x, int k, int y) {
    assert(q>=0 && q<=42 && min({x,k,y})>=0);
    vector<vector<vector<int>>> tab(q/2+1,vector<vector<int>>(q+1,vector<int>(q+1,-1)));
    long long count=0;
    for (int h=0; 2*h<=q; ++h) for (int z=0; 2*h+z<=q; ++z) {
        // Of the mixed edges, a and b are unpaired on the X and Y side.
        for (int b=0; b<=min(k,q-2*h-z); ++b) for (int a=0; a<=q-2*h-z-b; ++a) {
            int e=q-2*h-z-b-a, tx=e+a+h, ty=e+b+h;
            for (int f=h; f<=min(tx-a,z+b+h); ++f) for (int g=h; g<=min(ty-b,z+a+h); ++g) {
                int ix=q-tx-f, iy=q-ty-g, rx=q-f, ry=q-g;
                int mixed=max(0,ix-z)+max(0,iy-z);
                int forced=mixed+max(0,h+z-min(f,g));
                int pairs=tx*ty, spare=max(0,y-ry);
                int singles=max(a,rx-x)*iy+max(b,ry-y)*ix;
                for (int c=0; c<=min({x-ix-f,tx-f-a,e}); ++c) {
                    for (int d=0; d<=min(e-c,ty-g-b); ++d) {
                        int other=ix*(ty-d)+iy*(tx-c)+ix*iy;
                        // l and r count short entries among fully marked doubles.
                        for (int l=0; l<=min(f,tx-c-d); ++l) {
                            for (int r=0; r<=min(g,ty-d-c); ++r) {
                                ++count;
                                int stops=min({a+h+c,b+h+d,c+l,d+r});
                                if (h && tx==h && ty==h) stops=min(stops,h-1);
                                int first=max(pairs-e-stops+forced,pairs+other-rx-ry);
                                int extra=pairs-c*r-d*l-c*d;
                                int second=extra-e-min({stops,l,r});
                                int val=first+max(0,second)+mixed+2*z;
                                int full=pairs+other+extra+singles+2*z;
                                val=max(val,full-2*(rx+ry))+max(0,(f-l)*(spare-1)-spare);
                                int &cur=tab[max(f,g)][tx-c-l][ty-d-r];
                                if (cur<0 || cur>val) cur=val;
                            }
                        }
                    }
                }
            }
        }
    }
    cout << count;
    // Sort by increasing credit separately for each number of missed incidences.
    for (int miss=0; miss<=q/2; ++miss) {
        vector<array<int,3>> rows;
        for (int i=0; i<=q; ++i) for (int j=0; j<=q; ++j) {
            int v=tab[miss][i][j];
            if (v>=0) rows.push_back({v,-i,-j});
        }
        sort(rows.begin(),rows.end());
        vector<int> seen(q+1,-1);
        for (auto [v,ni,nj]:rows) if (seen[-ni]<-nj) {
            cout << ' ' << v << ' ' << miss << ' ' << -ni << ' ' << -nj;
            for (int t=0; t<=-ni; ++t) seen[t]=max(seen[t],-nj);
        }
    }
    cout << endl;
}

int main() {
    int q,x,k,y;
    while (cin >> q >> x >> k >> y) edges(q,x,k,y);
}
