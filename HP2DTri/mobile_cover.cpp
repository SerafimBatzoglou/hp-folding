// Exhaustion through 71 gaps. See THEOREM.md.
#include "mobile.hpp"
#include "component.hpp"
#include <fstream>
#include <memory>

namespace mobile {
constexpr int missing=-120;
using Values=vector<int8_t>;
using Prefix=vector<pair<int,int>>;
struct Node {
    Values v;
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
            auto node=make_unique<Node>(Node{std::move(b),k!=0,t->length+1,{}});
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
    Prefix step(const Prefix& prefix,int k) {
        Prefix out;
        for (auto [i,v]:prefix) for (auto e:g.edges[i][k]) {
            if (values[e.to]<0) out.emplace_back(e.to,0);
            values[e.to]=max(values[e.to],v+3*e.value);
        }
        for (auto& [j,v]:out) {
            v=values[j];
            values[j]=-1;
        }
        assert(!out.empty());
        return out;
    }

    void direct(const string& w,const Prefix& prefix,int target) {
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

    // Every member of the family is w followed by a suffix in t.
    void visit(const Node& t,const Prefix& prefix,const string& w,int target) {
        ++calls;
        for (auto [i,v]:prefix) if (t.v[i]!=missing && v+t.v[i]>=target) return;
        if (!t.length) {
            direct(w,prefix,target);
            return;
        }
        array<Prefix,3> cache;
        for (auto [k,child]:t.links) {
            if (cache[k].empty()) cache[k]=step(prefix,k);
            visit(*child,cache[k],w+"0SL"[k],target+charge(k,*child));
        }
    }

    void run() {
        Values empty;
        for (bool ok:g.final) empty.push_back(ok?0:missing);
        vector<Layer> layers(72);
        layers[0].push_back(make_unique<Node>(Node{std::move(empty),true,0,{}}));
        long long links=0;
        for (int n=1;n<=71;n++) {
            auto& layer=layers[n];
            layer=extend(g,layers[n-1]);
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
                }
            }
            if (n<=35 || n%5==0 || n==71)
                cout<<n<<" gaps, "<<layer.size()<<" profiles, minimum "<<low
                    <<", refined "<<bad<<", layouts "<<exceptions-before<<endl;
            if (n==35) for (int i=0;i<35;i++) layers[i].clear();
            if (n>=35) {
                for (auto& t:layer) t->links.clear();
                layers[n-1].clear();
            }
        }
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
