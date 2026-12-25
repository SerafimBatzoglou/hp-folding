// Two thirds for h <= 19, see SHORT.md.
#define HP_TWO_THIRDS
#define HP_PREFIX_GENERATOR
#include "finite.cpp"
#include "frontier.hpp"
#include "component.hpp"
#include <fstream>

const frontier::Graph graph(true);
map<string,int> records;
int nPort=0,nGraph=0,nLayout=0;

int solve(const string& w) {
    const int n=int(graph.edges.size());
    vector<int> a(n,-1),b(n,-1);
    vector<int> live{graph.cls[0]},next;
    a[live.front()]=0;
    for (char c:w) {
        int f=trit(c);
        for (int i:live) {
            for (auto e:graph.edges[i][f]) {
                if (b[e.to]<0) next.push_back(e.to);
                b[e.to]=max(b[e.to],a[i]+e.value);
            }
            a[i]=-1;
        }
        a.swap(b);
        live.swap(next);
        next.clear();
    }
    int best=-1;
    for (int i:live) if (graph.final[i]) best=max(best,a[i]);
    return best;
}

void direct(const string& w) {
    int s=stripScore(w),u=upper(w);
    if (3*s<2*u) {
        ++nPort;
        u=min(u,component::portBound(w));
    }
    if (3*s<2*u) {
        ++nGraph;
        s=max(s,solve(w));
        if (3*s<2*u) s=max(s,solve(string(w.rbegin(),w.rend())));
    }
    if (3*s<2*u) {
        ++nLayout;
        s=max(s,records.at(w));
    }
    assert(3*s>=2*u);
    verifiedSlack=min(verifiedSlack,3*s-2*u);
}

int main(int argc,char** argv) {
    assert(argc==2);
    readCatalog();
    ifstream data(argv[1]);
    string w;
    int value;
    while (data>>w>>value) records.emplace(w,value);
    assert(data.eof());
    for (int n=1;n<=12;n++)
        for (int z=power(n);z<2*power(n);z++) direct(word(z));
    Check(6).run(18);
    cout<<explicitCount<<" concrete words, "<<nPort<<" component tests, "
        <<nGraph<<" graph tests, "<<nLayout<<" layouts"<<endl;
    cout<<"Verified two thirds on N = 1..18, minimum direct margin "
        <<verifiedSlack<<endl;
}
