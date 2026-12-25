// All-length certificate for the moving window. See THEOREM.md.
#include "../mobile.hpp"
#include <bitset>
#include <set>
#include <fstream>
#include <deque>

namespace mobile {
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
                if (r>=-76) b[i]=min(r,80);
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
    struct Arc{int j,k,p;};
    vector<vector<Arc>> ins(pool.size());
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
                if (valid) {found=true;ins[t].push_back({j,k,cost});break;}
            }
            assert(found);
            count++;
        }
    }


    assert(count==13326 && least==-43);
    vector<int> active{0};
    for(auto &list:kept)for(int x:list)if(x)active.push_back(x);
    vector<array<int,3>> jump(pool.size());
    for(int i=0;i<int(active.size());i++)for(auto [j,k,c]:ins[active[i]])jump[j][k]=i;
    ofstream out("rate.dat");
    for(int x:active){auto& a=pool[x];out<<a.pos<<" "<<jump[x][0]<<" "<<jump[x][1]<<" "<<jump[x][2];for(auto v:a.values)out<<" "<<(int)v;out<<"\n";}
    ofstream arcs("arcs.dat");
    for(int i=0;i<int(g.edges.size());i++)for(int k=0;k<3;k++)for(auto e:g.edges[i][k])
      arcs<<i<<" "<<k<<" "<<e.to<<" "<<e.value<<"\n";
    cout<<active.size()<<" nodes"<<endl;
}
}
void exportRate(){ mobile::Graph g;g.states.clear();g.physical.clear();mobile::certify<14,5,0>(g,-43);}

// Use a greedy covering set of offers per class and letter. A payment
// in one column can choose a different witness at every profile.
// Only the columns reachable through the chosen offers are retained.
using namespace mobile;
constexpr int N=4442,M=7227;
using claims=bitset<N>;
struct Rec{int p;int head[3];};
void cover(){
 ifstream rate("rate.dat"),arcs("arcs.dat");int i,k,j,v;
 vector<List> out(M);while(arcs>>i>>k>>j>>v)out[i][k].push_back({j,v});
 vector<Rec> rec(N);
 vector<vector<int8_t>> a(M,vector<int8_t>(N));
 for(int x=0;x<N;x++){
  auto& r=rec[x]; rate>>r.p;for(auto& y:r.head)rate>>y;
  for(i=0;i<M;i++){rate>>v; a[i][x]=v;}
 }
 assert(rate);
 ofstream result("minimal.dat");
 vector<bool> used(M); used[0]=1;
 vector<int> active{0}; int edges=0;int mx=0;
 for(int ix=0;ix<int(active.size());ix++){
  int i=active[ix]; result<<i;
  for(int k=0;k<3;k++){
   claims need;
   vector<claims> sat(out[i][k].size());
   for(int x=0;x<N;x++){
     int y=rec[x].head[k];if(a[i][y]==-125)continue;
     int t=a[i][y]+5*(4-(k==2)-(k==0&&rec[x].p));need.set(x);
     for(int r=0;r<int(sat.size());r++){
       auto e=out[i][k][r];
       if(a[e.to][x]!=-125&&a[e.to][x]+14*e.value>=t)sat[r].set(x);
     }
   }
   int count=0;
   while(need.any()){
    double top=0;int best=-1;
    for(int r=0;r<int(sat.size());r++){
      auto e=out[i][k][r];double score=(need&sat[r]).count()*(used[e.to]?2:1);
      if(score>top){top=score;best=r;}
    }
    assert(best>=0);auto e=out[i][k][best];need&=~sat[best];
    result<<" "<<k<<","<<e.to<<","<<e.value;count++;edges++;
    if(!used[e.to]){used[e.to]=true;active.push_back(e.to);}
   }
   mx=max(mx,count);
  }
  result<<"\n";
 }
 ofstream columns("columns.bin", ios::binary);
 for(i=0;i<M;i++)for(auto x:a[i])columns.put((!used[i]||x==-125)?0:int(x)+174);
 assert(columns.good());
 cout<<active.size()<<" active and "<<edges<<" edges, max "<<mx<<" per letter"<<endl;
}
int main(){exportRate();cover();}
