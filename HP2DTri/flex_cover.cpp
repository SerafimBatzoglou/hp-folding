// All-length certificate for the expanded frontier. See FLEX.md.
#include "frontier.hpp"

namespace frontier {
constexpr int absent=-125;
using Profile=vector<int8_t>;
struct Record {bool pos; Profile values;};
using Family=array<vector<int>,2>;

Profile base(const Graph& g) {
    Profile a;
    for (bool ok:g.final) a.push_back(ok?0:absent);
    return a;
}

bool lower(const Profile& a,const Profile& b) {
    for (int i=0;i<int(a.size());i++) if (a[i]>b[i]) return false;
    return true;
}

template<int unit,int rate,int extra>
void certify(const Graph& g,int guarantee) {
    Family kept;
    vector<Record> pool{{true,base(g)}};
    int n=int(g.edges.size());
    for (int index=0;index<int(pool.size());index++) {
        if (pool[index].values.empty()) continue;
        auto [positive,a]=pool[index];
        for (int k=0;k<3;k++) {
            int price=rate*(4-(k==2)-(k==0 && positive))+extra;
            Profile b(n,absent);
            for (int i=0;i<n;i++) {
                int r=absent;
                for (auto e:g.edges[i][k])
                    if (a[e.to]!=absent) r=max(r,a[e.to]+unit*e.value-price);
                if (r>=-110) b[i]=min(r,120);
            }
            auto& list=kept[k!=0];
            if (any_of(list.begin(),list.end(),[&](int j){return lower(pool[j].values,b);}))
                continue;
            erase_if(list,[&](int j){
                if (!lower(b,pool[j].values)) return false;
                Profile().swap(pool[j].values);
                return true;
            });
            list.push_back(int(pool.size()));
            pool.push_back({k!=0,std::move(b)});
        }
    }

    // Check only the final tables. Each inclusion uses the original
    // weighted recurrence, without either cutoff used in the search.
    kept[1].push_back(0);
    int least=0,count=0;
    for (int p:{0,1}) for (int j:kept[p]) {
        const auto& a=pool[j].values;
        assert(pool[j].pos==p && int(a.size())==n);
        assert(a[g.cls[0]]>=guarantee);
        least=min(least,int(a[g.cls[0]]));
        for (int k=0;k<3;k++) {
            vector<int> best(n,-10000);
            for (int i=0;i<n;i++)
                for (auto e:g.edges[i][k]) if (a[e.to]!=absent)
                    best[i]=max(best[i],int(a[e.to])+unit*e.value);
            const int cost=extra+rate*(k==2?3:k==1?4:p?3:4);
            bool found=false;
            for (int t:kept[k!=0]) {
                const auto& v=pool[t].values;
                bool valid=true;
                for (int i=0;i<n;i++)
                    if (v[i]!=absent && best[i]<v[i]+cost) {
                        valid=false;
                        break;
                    }
                if (valid) {found=true;break;}
            }
            assert(found);
            count++;
        }
    }
    cout<<unit<<" S - "<<rate<<" B - "<<extra<<" N >= "<<least<<", "
        <<count/3<<" profiles including empty, "<<count<<" inclusions"<<endl;
}
} // namespace frontier

int main() {
    frontier::Graph g(true);
    std::cout<<g.states.size()<<" states, "<<g.edges.size()<<" classes"<<std::endl;
    g.physical.clear();
    g.states.clear();
    frontier::certify<18,6,1>(g,-53);
    frontier::certify<20,7,0>(g,-61);
}
