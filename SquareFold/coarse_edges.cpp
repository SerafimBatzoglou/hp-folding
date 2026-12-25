// S132–133. Build the raw edge-class minima of replay_inner_counts.collect.
// Each entry specifies an exact pair of statistics. No monotone closure here.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <string>
using namespace std;

void collect(int q) {
    int tab[43][43];
    for (auto& row:tab) fill(row,row+43,1000000);
    long long count=0;
    for (int h=0;2*h<=q;++h) for (int z=0;2*h+z<=q;++z)
    for (int a=0;a+z+2*h<=q;++a) for (int b=0;b+a+z+2*h<=q;++b) {
        int e=q-2*h-z-a-b, tx=e+a+h, ty=e+b+h;
        for (int f=h;f<=min(z+b+h,tx-a);++f)
        for (int g=h;g<=min(z+a+h,ty-b);++g) {
            int ix=z+b+h-f, iy=z+a+h-g, rx=tx+ix, ry=ty+iy;
            int mixed=max(0,ix-z)+max(0,iy-z);
            int forced=mixed+max(0,h+z-min(f,g));
            for (int c=0;c<=tx-f-a;++c)
            for (int d=0;d<=min(e-c,ty-g-b);++d) {
                ++count;
                int A=tx-f-c, B=ty-g-d;
                int l=f-max(0,d-A), r=g-max(0,c-B);
                int stop=min({a+h+c,b+h+d,c+l,d+r});
                if (h && tx==h && ty==h) stop=h-1;
                int keep=max(0,tx*ty-c*r-d*l-c*d-e-min({stop,l,r}));
                int other=ix*(ty-d)+iy*(tx-c)+ix*iy;
                int base=max(tx*ty-e-stop+forced,tx*ty+other-rx-ry);
                int value=base+keep+mixed+2*z;
                assert(value+11>=4*q && c+z+b+h<=q && min(rx,ry)<=q);
                int& prev=tab[c+z+b+h][min(rx,ry)];
                prev=min(prev,value);
            }
        }
    }
    cout<<q<<' '<<count;
    for (int i=0;i<=q;++i) for (int j=0;j<=q;++j)
        if (tab[i][j]<1000000) cout<<' '<<i<<' '<<j<<' '<<tab[i][j];
    cout<<endl;
}

int main(int argc,char** argv) {
    assert(argc<=2);
    int limit=argc==2 ? stoi(argv[1]) : 34;
    assert(0<=limit && limit<=42);
    for (int q=0;q<=limit;++q) collect(q);
}
