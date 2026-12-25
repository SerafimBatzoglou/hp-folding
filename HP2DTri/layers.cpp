// Fixed-length suffix profiles. See LAYERS.md.
// The word in the last column is a search diagnostic. Only the
// fourth column, the minimum over the entire family, is used.
#include "frontier.hpp"
using namespace frontier;
using v = vector<int8_t>;
struct Profile { v a; string w; };

bool le(const v& a,const v& b) {
    for (int i=0;i<int(a.size());i++) if (a[i]>b[i]) return false;
    return true;
}

int main(int argc,char** argv) {
    assert(argc==2 && atoi(argv[1])>=1);
    Graph g(true);
    assert(g.cls[0]==0);
    g.states.clear();
    g.physical.clear();
    int n=g.edges.size();
    array<vector<Profile>,2> prev;
    v base;
    for (bool ok:g.final) base.push_back(ok?0:-120);
    prev[1].push_back({base,""});

    for (int len=1;len<=atoi(argv[1]);len++) {
        array<vector<Profile>,2> nx;
        for (int k=0;k<3;k++) for (int p:{0,1}) for (auto& x:prev[p]) {
            v b(n,-120);
            int cost=4-(k==2)-(p&&k==0)-(len==1&&k!=0);
            for (int i=0;i<n;i++) {
                int r=-120;
                for (auto e:g.edges[i][k])
                    if (x.a[e.to]!=-120) r=max(r,x.a[e.to]+3*e.value-cost);
                if (r>=-17) b[i]=min(26,r);
            }
            auto& group=nx[k!=0];
            bool skip=false;
            for (auto& y:group) if (le(y.a,b)) {skip=true;break;}
            if (skip) continue;
            erase_if(group,[&](auto& y){return le(b,y.a);});
            group.push_back({std::move(b),x.w+"0SL"[k]});
        }

        int worst=100,fail=0;
        string word;
        for (int p:{0,1}) for (auto& x:nx[p]) {
            int y=x.a[0]+p;
            if (y<worst) {worst=y;word=x.w;}
            fail+=y<7;
        }
        cout<<len<<" "<<nx[0].size()+nx[1].size()<<" "<<fail<<" "<<worst<<" "<<word<<endl;
        prev.swap(nx);
    }
}
