// Reverse induction over all suffixes. See FRONTIER.md.
#include "frontier.hpp"

namespace frontier {

constexpr int missing=-120;
using Profile=vector<int8_t>;
using Families=array<vector<Profile>,2>;

Profile emptyProfile(const Graph& g) {
    Profile a;
    for (bool ok:g.final) a.push_back(ok?0:missing);
    return a;
}
bool lower(const Profile& a,const Profile& b) {
    for (int i=0;i<int(a.size());i++)
        if (a[i]>b[i]) return false;
    return true;
}

Families generate(const Graph& g) {
    Families out;
    vector<pair<bool,Profile>> queue{{true,emptyProfile(g)}};
    for (size_t j=0;j<queue.size();j++) {
        auto [pos,a]=queue[j];
        for (int x=0;x<=2;x++) {
            Profile b(a.size(),missing);
            int price=4-(x==2)-(x==0 && pos);
            for (int s=0;s<int(g.edges.size());s++) {
                int v=missing;
                for (auto e:g.edges[s][x])
                    if (a[e.to]!=missing) v=max(v,a[e.to]+3*e.value-price);
                if (v>=-18) b[s]=min(v,22);
            }
            auto& list=out[x!=0];
            if (any_of(list.begin(),list.end(),[&](auto& u){return lower(u,b);}))
                continue;
            erase_if(list,[&](auto& u){return lower(b,u);});
            list.push_back(b);
            queue.emplace_back(x!=0,std::move(b));
        }
    }
    return out;
}

// Direct test of the certificate. Here missing values are handled by
// the absence of a witness. No floor, ceiling or search heuristics.
void check(const Graph& g,Families lists) {
    lists[1].push_back(emptyProfile(g));
    int count=0,worst=0;
    for (int p=0;p<2;p++) for (auto& a:lists[p]) {
        int value=a[g.cls[0]];
        assert(value>=-7);
        worst=min(worst,value);
        for (int f=0;f<3;f++) {
            int charge=f==2 ? 3 : f==1 ? 4 : p==1 ? 3 : 4;
            vector<int> best(g.edges.size(),-100000);
            for (int i=0;i<int(best.size());i++)
                for (auto edge:g.edges[i][f]) {
                    if (a[edge.to]==missing) continue;
                    best[i]=max(best[i],int(a[edge.to])+3*edge.value);
                }
            bool found=false;
            for (auto& candidate:lists[f!=0]) {
                bool valid=true;
                for (int i=0;i<int(best.size());i++)
                    if (candidate[i]!=missing && best[i]<candidate[i]+charge) {
                        valid=false;
                        break;
                    }
                if (valid) {found=true;break;}
            }
            assert(found);
            ++count;
        }
    }
    cout<<lists[0].size()+lists[1].size()-1<<" profiles plus empty, "
        <<count<<" inclusions, minimum "<<worst<<endl;
}
} // namespace frontier

int main() {
    frontier::Graph graph;
    std::cout<<graph.states.size()<<" states, "<<graph.edges.size()<<" classes"<<std::endl;
    auto lists=frontier::generate(graph);
    frontier::check(graph,std::move(lists));
}
