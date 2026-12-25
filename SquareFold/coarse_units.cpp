// S132–133. Unit-first construction of the S94/S99 incidence table.
// The two actual long-entry counts can only increase the lower bound.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>

using namespace std;

void table(int q) {
    vector<array<int,4>> parts;
    for (int f=0;2*f<=q;++f) for (int c=0;c+2*f<=q;++c)
        for (int i=0;i+c+2*f<=q;++i) parts.push_back({f,c,i,q-2*f-c-i});
    vector<vector<int>> tab(q+1,vector<int>(q+1,1000000));
    long long tested=0;
    for (int v=0;v<int(parts.size());++v) {
        auto [f,c,i,A]=parts[v];
        for (int w=0;w<=v;++w) {
            auto [g,d,j,B]=parts[w];
            int lo=max(0,c+d+f+i+g+j-q);
            int hi=min(f+i,g+j);
            if (lo>hi) continue;
            int n=max(0,d-A), m=max(0,c-B);
            int r=q-f, s=q-g, t=r-i, u=s-j;
            int second=f*g+A*u+(f+c)*B+n*d+c*m;
            int other=i*(g+B)+j*(f+A)+i*j-r-s;
            for (int z=lo;z<=hi;++z) {
                int e=q-f-i-g-j+z;
                int start=max({0,g+j-z-A,f+i-z-B});
                int last=min({f,g,g+j-z,f+i-z});
                for (int h=start;h<=last;++h) {
                    ++tested;
                    int stops=min({f+c-n,g+d-m,t+c-e,u+d-e});
                    if (h && h==f && h==g && A+B+c+d==0) stops=min(stops,h-1);
                    int keep=max(0,second-e-min({stops,f-n,g-m}));
                    int one=max(0,i-z)+max(0,j-z);
                    int two=max(0,z-min(f,g)+h);
                    int val=max(r*s-c*j-d*i-r-s,t*u-e-stops+max(one+two,other))
                            +keep+2*z+one;
                    int cap=min(r,s);
                    for (int x:{f+c+i,g+d+j}) tab[x][cap]=min(tab[x][cap],val);
                }
            }
        }
    }
    cout<<q<<' '<<tested;
    for (int x=0;x<=q;++x) for (int p=q;p>=0;--p) {
        int& b=tab[x][p];
        if (x>0) b=min(b,tab[x-1][p]);
        if (p<q) b=min(b,tab[x][p+1]);
        assert(0<=b && b<1000000);
        cout<<' '<<b;
    }
    cout<<endl;
}

int main(int argc,char** argv) {
    assert(argc<=2);
    int limit=argc==2 ? stoi(argv[1]) : 34;
    assert(0<=limit && limit<=42);
    for (int q=0;q<=limit;++q) table(q);
}
