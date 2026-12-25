// Exhaustion through 71 gaps. See THEOREM.md.
#include "../mobile.hpp"
#include "../component.hpp"
#include <set>
#include <unordered_map>
#include <fstream>
#include <memory>

namespace mobile {
constexpr int missing=-120;
using Values=vector<int8_t>;
using Prefix=vector<pair<int,int>>;
struct Node {
    Values v;
    mutable Values needed{};
    mutable int id=0;
    bool positive;
    int length;
    vector<pair<int,Node*>> links;
};
using Layer=vector<unique_ptr<Node>>;

int charge(int k,const Node& suffix) {
    return 4-(k==2)-(k==0 && suffix.positive)-(suffix.length==0 && k!=0);
}

bool weaker(const Values& x,const Values& y) {
    for (int i=0;i<int(x.size());i++) if (x[i]>y[i]) return false;
    return true;
}

Layer extend(const Graph& g,const Layer& old) {
    array<Layer,2> next;
    for (int k=0;k<3;k++) for (auto& t:old) {
        int price=charge(k,*t);
        Values b(g.edges.size(),missing);
        for (int i=0;i<int(b.size());i++) {
            int best=missing;
            for (auto e:g.edges[i][k]) if (t->v[e.to]!=missing)
                best=max(best,t->v[e.to]+3*e.value-price);
            if (best>=-17) b[i]=min(26,best);
        }
        auto& group=next[k!=0];
        Node* dest=nullptr;
        for (auto& u:group) if (weaker(u->v,b)) {dest=u.get();break;}
        if (!dest) {
            auto node=make_unique<Node>(Node{std::move(b),{},0,k!=0,t->length+1,{}});
            dest=node.get();
            erase_if(group,[&](auto& u) {
                if (!weaker(dest->v,u->v)) return false;
                dest->links.insert(dest->links.end(),u->links.begin(),u->links.end());
                return true;
            });
            group.push_back(std::move(node));
        }
        dest->links.emplace_back(k,t.get());
    }
    Layer result;
    for (auto& group:next) for (auto& t:group) result.push_back(std::move(t));
    return result;
}

// Check all final links without trusting the search or the clipping.
// For each previous node and flag there must be exactly one parent.
// At every claimed coordinate check the existence of a paying edge.
long long validate(const Graph& g,const Layer& old,const Layer& next,int n) {
    map<const Node*,int> seen;
    for (auto& p:old) seen.emplace(p.get(),0);
    for (auto& x:next) {
        assert(x->length==n && !x->links.empty());
        for (auto [k,t]:x->links) {
            assert(0<=k && k<3 && x->positive==(k!=0));
            int& flags=seen.at(t);
            assert(!(flags&(1<<k)) && t->length==n-1);
            flags|=1<<k;
            int fee=(k==1?4:k==2?3:t->positive?3:4);
            if (n==1 && k>0) --fee;
            for (int i=0;i<int(x->v.size());i++) {
                if (x->v[i]==missing) continue;
                bool found=false;
                for (auto e:g.edges[i][k])
                    if (t->v[e.to]!=missing && 3*e.value+t->v[e.to]>=x->v[i]+fee) {
                        found=true;
                        break;
                    }
                assert(found);
            }
        }
    }
    for (auto [p,flags]:seen) assert(flags==7);
    return 3LL*old.size();
}

struct Replay {
    const Graph& g;
    map<string,int> table;
    vector<int> values;
    ofstream trace;
    long long calls=0, leaves=0, reversed=0, exceptions=0;
    explicit Replay(const Graph& graph,const char* filename):
            g(graph),values(g.edges.size(),-1) {
        ifstream in(filename);
        assert(in);
        string w;
        int s;
        while (in>>w>>s) {
            assert(s>=0 && w.size()<=25 && w.find_first_not_of("0SL")==string::npos);
            auto result=table.emplace(w,s);
            assert(result.second);
        }
        assert(in.eof() && table.size()==1008);
    }

    // Reachable graph classes and their maximum credits, times three.
    // For each reached class keep just the final edge of one best path.
    using Parent = vector<pair<int,int>>;
    vector<array<Parent,3>> ancestry = vector<array<Parent,3>>(72);
    vector<int> program;
    map<vector<int>,int> refs;
    ofstream pathList{"prefixes.txt"};

    void emit(string const&w,int last){
        vector<int> path(w.size());
        for(int a=int(w.size())-1;a>=0;--a) {
            int k=w[a]=='0'?0:w[a]=='S'?1:2;
            auto [i,id]=ancestry[a][k][last];
            path[a]=id;
            last=i;
        }
        assert(last==g.cls[0]);
        auto [it,newPath]=refs.emplace(path,int(refs.size()));
        if(newPath){
            pathList<<path.size();
            for(int i:path)pathList<<" "<<i;
            pathList<<"\n";
        }
        program.push_back(it->second);
    }

    Prefix step(const Prefix& prefix,int k,int depth) {
        auto& pred=ancestry[depth][k];
        pred.resize(g.edges.size());
        Prefix out;
        for (auto [i,v]:prefix) for (auto e:g.edges[i][k]) {
            if (values[e.to]<0) out.emplace_back(e.to,0);
            if(values[e.to]<v+3*e.value){
                values[e.to]=v+3*e.value;
                pred[e.to]={i,e.action};
            }
        }
        for (auto& [j,v]:out) {
            v=values[j];
            values[j]=-1;
        }
        assert(!out.empty());
        return out;
    }

    void direct(const string& w,const Prefix& prefix,int target) {
        program.push_back(-2-int(leaves));
        ++leaves;
        int r=0,l=0;
        bool prev=true;
        for (char c:w) {
            r+=prev && c=='0';
            l+=c=='L';
            prev=c!='0';
        }
        int conflict=4*int(w.size())+7-r-l-(w[0]!='0')-(w.back()!='0');
        assert(target==conflict);
        int u=min(conflict/2,component::portBound(w));
        if (trace.is_open()) trace<<w<<' '<<u<<'\n';
        int best=-1;
        for (auto [i,v]:prefix) if (g.final[i]) best=max(best,v);
        assert(best>=0);
        if (best>=2*u) return;
        ++reversed;
        if (3*g.score(string(w.rbegin(),w.rend()))>=2*u) return;
        ++exceptions;
        if (!table.contains(w) || 3*table.at(w)<2*u) {
            cerr<<"Uncovered "<<w<<" upper "<<u<<endl;
            abort();
        }
    }

    int taken[72][7300]={};
    void require(const Node &t,int i,int v) {
      int x=max(v,-17);
      assert(t.v[i]>=x);
      if(t.needed.empty())t.needed.resize(g.edges.size(),missing);
      t.needed[i]=max(x,(int)t.needed[i]);
      taken[t.length][i]++;
    }
    struct Orders {
        vector<array<set<int>,3>> active;
        Orders(): active(7227) {}
    };
    vector<Orders> orders = vector<Orders>(72);
    void exportLayers(const vector<Layer>& layers) {
        for(int n=0;n<=71;++n) {
            ofstream file("layer"+to_string(n)+".txt");
            const auto& layer=layers[n];
            file<<layer.size()<<"\n";
            for(auto &u:layer) {
                file<<u->positive<<" "<<u->links.size();
                for(auto [k,t]:u->links)file<<" "<<k<<" "<<t->id;
                file<<"\n";
            }
            for(int i=0;i<int(g.edges.size());++i)if(taken[n][i]) {
                file<<i;
                for(auto &op:orders[n].active[i]) {
                    file<<" "<<op.size();
                    for(int w:op)file<<" "<<w;
                }
                for(auto &u:layer)if(!u->needed.empty()&&u->needed[i]!=missing)
                    file<<" "<<u->id<<" "<<int(u->needed[i]);
                file<<"\n";
            }
            assert(file.good());
        }
    }
    void propagate(const vector<Layer>& layers){
      long long total=0, entries=0;
      for(int n=71;n>0;--n) {
        int active=0,claims=0; long long payments=0;
        for(int i=0;i<int(g.edges.size());i++)active+=taken[n][i]!=0;
        for(auto &u:layers[n]){
          if(u->needed.empty())continue;
          for(int i=0;i<int(g.edges.size());i++){
            int z=u->needed[i]; if(z==missing)continue;
            claims++;
            for(auto [k,t]:u->links){
              int goal=z+charge(k,*t);int best=-1,top=-100000,val=-1,edge=-1;
              for(auto e:g.edges[i][k]){
                int b=t->v[e.to]; if(b==missing||b+3*e.value<goal)continue;
                int prior=t->needed.empty()?missing:t->needed[e.to];
                int merit=(prior!=missing?10000:0)+(prior>=goal-3*e.value?10000:0)+
                         (taken[n-1][e.to]?500:0)+b+3*e.value;
                if(merit>top){top=merit;best=e.to;val=goal-3*e.value;edge=e.action;}
              }
              assert(best!=-1);
              orders[n].active[i][k].insert(edge);
              require(*t,best,val);
              ++payments;
            }
          }
        }
        cout<<"Back "<<n<<" width "<<active<<" cells "<<claims<<" payments "<<payments<<endl;
        total+=payments;entries+=claims;
      }
      cout<<entries<<" cells, "<<total<<" payments"<<endl;
    }

    // Every member of the family is w followed by a suffix in t.
    void visit(const Node& t,const Prefix& prefix,const string& w,int target) {
        ++calls;
        int best=-1,val=0,top=-1000;
        for(auto [i,v]:prefix)if(t.v[i]!=missing&&v+t.v[i]>=target){
           int merit=(taken[t.length][i]?100:0)+v+t.v[i];
           if(merit>top){best=i;val=target-v;top=merit;}
           if(top>=target+102)break;
        }
        if(best>=0){require(t,best,val);emit(w,best);return;}
        if (!t.length) {
            direct(w,prefix,target);
            return;
        }
        program.push_back(-1);
        array<Prefix,3> cache;
        for (auto [k,child]:t.links) {
            if (cache[k].empty()) cache[k]=step(prefix,k,int(w.size()));
            visit(*child,cache[k],w+"0SL"[k],target+charge(k,*child));
        }
    }

    void run() {
        Values empty;
        for (bool ok:g.final) empty.push_back(ok?0:missing);
        vector<Layer> layers(72);
        layers[0].push_back(make_unique<Node>(Node{std::move(empty),{},0,true,0,{}}));
        long long links=0;
        for (int n=1;n<=71;n++) {
            auto& layer=layers[n];
            layer=extend(g,layers[n-1]);
            for(int a=0;a<int(layer.size());++a)layer[a]->id=a;
            links+=validate(g,layers[n-1],layer,n);
            int low=1000,bad=0;
            auto before=exceptions;
            for (auto& t:layer) {
                int x=t->v[g.cls[0]]+t->positive;
                low=min(low,x);
                if (x<7) {
                    ++bad;
                    assert(n<=34);
                    visit(*t,{{g.cls[0],0}},"",7-t->positive);
                }else {
                    require(*t,g.cls[0],7-t->positive);
                    emit("",g.cls[0]);
                }
            }
            if (n<=35 || n%5==0 || n==71)
                cout<<n<<" gaps, "<<layer.size()<<" profiles, minimum "<<low
                    <<", refined "<<bad<<", layouts "<<exceptions-before<<endl;
        }
        ofstream plan("program.txt");
        for(int x:program)plan<<x<<"\n";
        cout<<program.size()<<" instructions, "<<refs.size()<<" distinct prefix paths"<<endl;
        refs.clear();
        propagate(layers);
        exportLayers(layers);
        cout<<links<<" checked links, "<<calls<<" family calls, "<<leaves
            <<" direct checks, "<<reversed<<" reversals, "<<exceptions<<" layouts"<<endl;
        cout<<"Verified N = 1..71"<<endl;
    }
};
} // namespace mobile

int main(int argc,char** argv) {
    assert(argc==2 || argc==3);
    mobile::Graph g;
    std::cout<<g.states.size()<<" states, "<<g.edges.size()<<" classes"<<std::endl;
    g.physical.clear();
    g.states.clear();
    int count=0;
    std::ofstream arcs("arcs.dat");
    for(int i=0;i<int(g.edges.size());i++)for(int k=0;k<3;k++)for(auto& e:g.edges[i][k]){
        e.action=count++;
        arcs<<i<<" "<<k<<" "<<e.to<<" "<<e.value<<"\n";
    }
    arcs.close();
    assert(arcs);
    mobile::Replay check(g,argv[1]);
    if (argc==3) {
        check.trace.open(argv[2]);
        assert(check.trace);
    }
    check.run();
    if (argc==3) {
        check.trace.close();
        assert(check.trace);
    }
}
