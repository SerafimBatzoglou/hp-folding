// Convert individual comparison words into paths of the verified graph.
// Build with C++20, run in ../.scratch after mobile_cover and rate_data.
#include "../mobile.hpp"
#include <fstream>

using namespace mobile;
struct Solver {
    Graph g;
    vector<List> out;
    map<string,int> layouts;
    Solver() : out(g.edges) {
        g.states.clear();
        g.physical.clear();
        int id=0;
        for(auto& a:out)for(auto& b:a)for(auto& e:b)e.action=id++;
        assert(id==247036);
        ifstream catalog("mobile-catalog");
        string w;int s;
        while(catalog>>w>>s)layouts.emplace(w,s);
        assert(layouts.size()==1008);
    }

    vector<int> path(const string &w, int target) {
        int n=int(out.size());
        vector<int> a(n),b(n);
        for(int i=0;i<n;i++)a[i]=g.final[i]?0:-1;
        vector<vector<Edge>> picks(w.size(),vector<Edge>(n));
        for(int t=int(w.size())-1;t>=0;t--){
            int k=w[t]=='0'?0:w[t]=='S'?1:2;
            for(int i=0;i<n;i++){
                int best=-1;
                for(auto e:out[i][k]){
                    if(a[e.to]>=0&&e.value+a[e.to]>best){
                        best=e.value+a[e.to];
                        picks[t][i]=e;
                    }
                }
                b[i]=best;
            }
            a.swap(b);
        }
        int i=g.cls[0];
        if(a[i]<0||3*a[i]<target)return {};
        vector<int> ids;
        for(auto& row:picks){
            Edge e=row[i];
            ids.push_back(e.action);
            i=e.to;
        }
        assert(g.final[i]);
        return ids;
    }

    void solve(){
        ifstream input("mobile-leaves");
        ofstream output("cases.txt");
        string w;
        int u,direct=0,back=0,cat=0;
        while(input>>w>>u){
            output<<w;
            if(layouts.count(w)&&3*layouts.at(w)>=2*u){
                output<<" C\n";
                cat++;
                continue;
            }
            auto ids=path(w,2*u);
            if(ids.empty()){
                ids=path(string(w.rbegin(),w.rend()),2*u);
                assert(ids.size()==w.size());
                output<<" R";
                ++back;
            }else{output<<" F";++direct;}
            for(auto x:ids)output<<" "<<x;
            output<<"\n";
            if((direct+back)%5000==0)cout<<direct+back<<" recorded paths"<<endl;
        }
        assert(input.eof()&&output.good()&&direct+back+cat==41754);
        cout<<direct<<" forward, "<<back<<" reverse, "<<cat<<" catalog"<<endl;
    }
};
int main(){Solver().solve();}
