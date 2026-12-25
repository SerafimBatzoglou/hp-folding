// Search for small inductive certificates for ROW_BANDS.
// The checker imports the original grammar independently of this search.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <deque>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;

using Word = vector<int>;  // bit mask for each letter position
using Rule = pair<Word,int>;
using Values = array<uint8_t,96>;
using Map = vector<pair<int,int>>;
constexpr int flip[] = {0,1,2,3,6,7,4,5,8,9,10,11,12,13,16,17,14,15,18};

struct Entry {
    Map ready;
    Values available{};
    array<pair<int,int>,19> next{};
};

struct Tape {
    bool rev;
    int weight;
    vector<Rule> rules;
    vector<Word> tails;
    vector<int> tail;
    map<Word,int> rank;
    map<Map,int> ids;
    deque<Entry> entries;

    int enter(Map m) {
        auto [it,added]=ids.emplace(m,entries.size());
        if (added) {
            auto &p=entries.emplace_back();
            p.ready=m;
            for (auto [k,h]:m) p.available[k]=h;
        }
        return it->second;
    }

    void setup(bool reverseRead, int multiplier, vector<Rule> original) {
        rev=reverseRead;
        weight=multiplier;
        rules=original;
        set<Word> suffixes;
        for (auto &[w,v]:rules) {
            if (rev) reverse(w.begin(),w.end());
            for (size_t j=1;j<w.size();++j) suffixes.emplace(w.begin()+j,w.end());
        }
        tails.assign(suffixes.begin(),suffixes.end());
        int n=tails.size();
        assert(n<=int(Values{}.size()));
        for(int i=0;i<n;++i) rank[tails[i]]=i;
        for(int i=0;i<n;++i) {
            auto &w=tails[i];
            tail.push_back(w.size()==1?-1:rank.at(Word(w.begin()+1,w.end())));
        }
        enter({});
    }

    pair<int,int> send(int id, int x) {
        if(rev) x=flip[x];
        auto &r=entries[id].next[x];
        if (r.first) return {r.first-1,r.second};
        int gain=0;
        Values live{};
        auto add=[&](int index,int h) {
            if(index<0) gain=max(gain,h);
            else live[index]=max<int>(live[index],h);
        };
        for(auto [i,v]:entries[id].ready) if ((tails[i][0]>>x)&1) add(tail[i],v);
        for(auto &[w,v]:rules) if ((w[0]>>x)&1)
            add(w.size()==1?-1:rank.at(Word(w.begin()+1,w.end())),v);
        Map m;
        for(int i=0;i<int(tails.size());++i) if (live[i]>gain)
            m.emplace_back(i,live[i]-gain);
        int j=enter(m);
        r={j+1,gain};
        return {j,gain};
    }

    int loss(int id,int other) const {
        if(id==other || !id) return 0;
        int cost=0;
        const auto &available=entries[other].available;
        for(auto [k,v]:entries[id].ready) cost=max(cost,v-available[k]);
        return weight*cost;
    }
};

struct Node {
    int flag,d;
    array<int,4> v{};
    bool keep=true;
};

struct Search {
    int a;
    Tape tape[4];
    deque<Node> all;
    vector<int> active[4];
    int tries=0;

    int loss(const Node &s, const Node &t, int cap) const {
        int cost=0;
        for(int i=0;i<4 && cost<=cap;++i) cost+=tape[i].loss(s.v[i],t.v[i]);
        return cost;
    }
    bool dominates(const Node &s, const Node &t) const {
        int cap=s.d-t.d;
        return cap>=0 && loss(s,t,cap)<=cap;
    }

    void add(Node t) {
        int k=t.flag;
        if(t.d<=0 && all.size()>=2) return;
        assert(t.d<=12*a);
        for (int f=k;f<4;f+=2) for(int i:active[f]) if(dominates(all[i],t)) return;
        for (int f=k;f>=0;f-=2) {
            auto &v=active[f];
            v.erase(remove_if(v.begin(),v.end(),[&](int i){
                if(!dominates(t,all[i])) return false;
                all[i].keep=false;
                return true;
            }),v.end());
        }
        active[k].push_back(all.size());
        all.push_back(t);
    }

    Node step(const Node &s,int m,int n) {
        const int cell[2][6]={{2,6,3,7,13,17},{4,1,5,8,15,18}};
        Node t{s};
        t.d+=a*(n<2?3:m<2||n<4||s.flag<2?6:8);
        t.flag=n%2+2*(n>=2);
        auto feed=[&](int start,int x) {
            for(int i=start;i<start+2;++i) {
                auto [j,h]=tape[i].send(t.v[i],x);
                t.v[i]=j;
                t.d-=h*tape[i].weight;
            }
        };
        if(m>=2)feed(0,m<4?0:9);
        feed(0,cell[m%2][n]);
        feed(2,cell[s.flag%2][m]);
        if(n>=2)feed(2,n<4?0:9);
        return t;
    }

    void solve() {
        add({2,0});
        add({3,0});
        for(size_t i=0;i<all.size();++i) if (all[i].keep) {
            ++tries;
            for (int m=0;m<6;++m) for (int n=0;n<6;++n) add(step(all[i],m,n));
        }
        int sum=0;
        for(auto &v:active) sum+=v.size();
        cerr<<"kept "<<sum<<" of "<<tries<<" processed"<<endl;
    }

    void tighten() {
        // Simultaneously raise the inductive debt ceilings subject to
        // coverage by the same collection of states.
        vector<Node> v;
        for(auto &row:active) for(int i:row)v.push_back(all[i]);
        int count=v.size(),cap=12*a;
        struct Edge { int target,charge; int best=-1; };
        vector<array<Edge,36>> edges(count);
        map<pair<int,array<int,4>>,int> keys;
        vector<Node> targets;
        for(int i=0;i<count;++i) for(int j=0;j<36;++j) {
            auto t=step(v[i],j/6,j%6);
            auto [it,fresh]=keys.emplace(make_pair(t.flag,t.v),keys.size());
            if(fresh) targets.push_back(t);
            edges[i][j]={it->second,t.d-v[i].d};
        }
        vector<int> limit(count,cap);
        vector<vector<pair<uint16_t,uint16_t>>> cache(targets.size());
        vector<bool> built(targets.size());
        assert(count<65536);
        auto candidates=[&](int k)->const auto & {
            if(!built[k]){
                built[k]=true;
                auto &t=targets[k];
                for(int j=0;j<count;++j) {
                    if(v[j].flag%2!=t.flag%2 || v[j].flag<t.flag)continue;
                    int gap=loss(v[j],t,cap);
                    if(gap<=cap)cache[k].emplace_back(j,gap);
                }
            }
            return cache[k];
        };
        int changes=1, rounds=0;
        while(changes>0) {
            changes=0;
            ++rounds;
            for(int i=0;i<count;++i) for(auto &e:edges[i]) {
                int need=limit[i]+e.charge;
                if(need<=0) continue;
                auto &opts=candidates(e.target);
                if(e.best>=0 && limit[opts[e.best].first]-opts[e.best].second>=need)continue;
                int maximum=-1;
                for(int z=0;z<int(opts.size());++z) {
                    auto [j,g]=opts[z];
                    int got=limit[j]-g;
                    if(maximum<got) {
                        maximum=got;
                        e.best=z;
                        if(maximum>=need) break;
                    }
                }
                if(maximum<need) {
                    limit[i]=maximum-e.charge;
                    assert(limit[i]>=v[i].d);
                    ++changes;
                }
            }
        }
        int improved=0;
        for(int i=0;i<count;++i) {
            improved+=(limit[i]>v[i].d);
            v[i].d=limit[i];
        }
        for(int i=0;i<count;++i) if(v[i].keep)
            for(int j=0;j<count;++j)
                if(i!=j && v[j].keep && v[i].flag%2==v[j].flag%2 &&
                    v[i].flag>=v[j].flag && dominates(v[i],v[j]))
                    v[j].keep=false;
        cerr<<"rounds "<<rounds<<" targets "<<targets.size()<<" improved "<<improved<<" remain "
            <<count_if(v.begin(),v.end(),[](const Node &n){return n.keep;})<<endl;
        vector<int> best;
        for(int mode=0;mode<6;++mode) {
            vector<int> assigned(count,-1);
            vector<bool> queued(count);
            deque<int> q;
            auto assign=[&](int i,int p) {
                if(p<=assigned[i])return;
                assigned[i]=p;
                if(!queued[i]) q.push_back(i);
                queued[i]=true;
            };
            for(int i=0;i<count;++i) if(v[i].flag>=2 && v[i].v==array<int,4>{}) assign(i,0);
            while(!q.empty()) {
                int i=q.front(); q.pop_front(); queued[i]=false;
                for(auto &e:edges[i]) {
                    int need=assigned[i]+e.charge;
                    if(need<=0)continue;
                    int bestValue=-1000000,pick=-1,amount=0;
                    for(auto [j,g]:candidates(e.target)) {
                        int slack=limit[j]-g-need;
                        if(slack<0)continue;
                        if(assigned[j]>=g+need) {pick=j;amount=g+need;break;}
                        if(!v[j].keep)continue;
                        int value=0;
                        if(mode%3==0)value=slack;
                        if(mode%3==1)value=slack-g;
                        if(mode%3==2)value=slack-20*g;
                        if(mode>=3 && assigned[j]>=0)value+=100000;
                        if(value>bestValue) {bestValue=value;pick=j;amount=g+need;}
                    }
                    assert(pick>=0);
                    assign(pick,amount);
                }
            }
            int size=count_if(assigned.begin(),assigned.end(),[](int x){return x>=0;});
            cerr<<size<<" ";
            if(best.empty() || size<count_if(best.begin(),best.end(),[](int x){return x>=0;}))
                best=assigned;
        }
        cerr<<endl;
        vector<Node> kept;
        for(int i=0;i<count;++i) if(best[i]>=0) {
            v[i].d=best[i];
            kept.push_back(v[i]);
        }
        cout<<kept.size()<<'\n';
        for(auto &s:kept) {
            cout<<s.flag<<' '<<s.d;
            for(int i=0;i<4;++i) {
                auto &m=tape[i].entries[s.v[i]].ready;
                cout<<' '<<m.size();
                for(auto [j,h]:m) cout<<' '<<j<<' '<<h;
            }
            cout<<'\n';
        }
        for(auto &s:kept) {
            for(int j=0;j<36;++j) {
                auto t=step(s,j/6,j%6);
                int target=-1;
                if(t.d>0) {
                    for(int z=0;z<int(kept.size());++z) {
                        auto &u=kept[z];
                        if(u.flag%2==t.flag%2 && u.flag>=t.flag && dominates(u,t)) {
                            target=z;
                            break;
                        }
                    }
                    assert(target>=0);
                }
                if(j)cout<<' ';
                cout<<target;
            }
            cout<<'\n';
        }
    }
};

int main() {
    int a,b,low,high,count;
    while(cin>>a>>b>>low>>high>>count) {
        Search s;
        s.a=a;
        vector<Rule> rules[2];
        for(int i=0;i<count;++i) {
            int n,l,h;
            cin>>n>>l>>h;
            Word w(n);
            for(auto &x:w)cin>>x;
            rules[0].push_back({w,l});
            rules[1].push_back({w,h});
        }
        for(int j=0;j<4;++j)
            s.tape[j].setup(j%2,3*b*(j<2?low:high),rules[j/2]);
        s.solve();
        s.tighten();
    }
}
