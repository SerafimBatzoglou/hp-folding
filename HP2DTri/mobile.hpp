// The moving-window graph. See THEOREM.md. C++20, assertions required.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

#ifdef NDEBUG
#error "Build with assertions enabled"
#endif

namespace mobile {
using namespace std;
struct Point {
    int x, y;
    Point operator+(Point q) const { return {x+q.x,y+q.y}; }
    bool operator==(const Point&) const = default;
};
constexpr Point O{0,0};
constexpr Point steps[]={{1,0},{1,1},{0,1},{-1,0},{-1,-1},{0,-1}};
using Mask=uint64_t;
inline Mask bit(Point p) {
    assert(abs(p.x)<=4 && abs(p.y)<=2);
    return Mask(1)<<(5*(p.x+4)+p.y+2);
}
inline Mask column(int x) { return 31*bit({x,-2}); }
inline Mask pillar(Point p,int sign) {
    Mask r=0;
    for (;abs(p.y)<=2;p.y+=sign) r|=bit(p);
    return r;
}

struct State {
    Mask hs, used;
    int right;
    bool operator==(const State&) const = default;
    bool terminal() const { return !(used&(bit({1,0})|bit({2,0}))); }
};
struct Hash {
    size_t operator()(const State& s) const {
        Mask b=s.used*10000019+s.hs*3359+s.right*47;
        return b^(b>>24);
    }
};
struct Action {
    Point q,a,b;  // new H, first P, last P in current relative coordinates
    int sign,lo,hi;
    Mask occupied,near;
};
struct Edge {
    int to,value;
    int action=-1;
};
using List=array<vector<Edge>,3>;
using Offers=array<map<int,int>,3>;

struct Graph {
    Mask top=0,bottom=0;
    array<vector<Action>,3> moves;
    vector<State> states;
    vector<List> physical,edges;
    vector<int> cls;
    vector<bool> final;

    Graph() {
        for (int x=-4;x<=4;x++) {
            top|=bit({x,2});
            bottom|=bit({x,-2});
        }
        generate();
        explore();
        compress();
    }

    void generate() {
        auto save=[&](int k,Point q,Point a,Point b,Mask m,int sign=0) {
            if (q==O || abs(q.y)>1 || q.x< -2) return;
            if (m&(bit(q)|bit(O))) return;
            Mask near=0;
            for (auto u:steps) near|=bit(q+u);
            int lo=min(q.x,0),hi=max(q.x,0);
            for (int x=-2;x<=2;x++) if (m&column(x)) {
                lo=min(lo,x);
                hi=max(hi,x);
            }
            moves[k].push_back({q,a,b,sign,lo,hi,m|bit(q),near});
        };
        for (auto a:steps) {
            save(0,a,O,O,0);
            for (auto d:steps) {
                Point b=a+d;
                save(1,b,a,O,bit(a));
                for (int s:{1,-1}) {
                    Mask m=pillar(a,s)|pillar(b,s);
                    if (a.x==b.x) {
                        Point c{a.x+s,s>0?max(a.y,b.y):min(a.y,b.y)};
                        m|=pillar(c,s);
                    }
                    for (auto e:steps) save(2,b+e,a,b,m,s);
                }
            }
        }
    }

    State update(State s,Action a,int right) const {
        Point q=a.q;
        int t=right-q.x;
        // First discard obsolete columns and translate horizontally.
        auto shift=[&](Mask m,int first) {
            m&=~Mask(0)<<(5*(4+first));
            return q.x>=0?m>>(5*q.x):m<<(-5*q.x);
        };
        Mask h=shift(s.hs|bit(q),right-3);
        Mask o=shift(s.used|a.occupied,right-2);
        // Translate by -q.y. A clipped occupancy bit can stand for
        // an entire half-line, while a remembered H is always exact.
        if (q.y==1) {
            h=(h&~bottom)>>1;
            o=(o&bottom)|(o&top)|((o&~bottom)>>1);
        } else if (q.y==-1) {
            h=(h&~top)<<1;
            o=(o&bottom)|(o&top)|((o&~top)<<1);
        }
        for (int x=t-2;x<=t;x++) {
            int l=3,r=-3;
            for (int y=-2;y<=2;y++) if (o&bit({x,y})) {
                l=min(l,y);
                r=max(r,y);
            }
            for (int y=l;y<=r;y++) o|=bit({x,y});
        }
        return {h,o,t};
    }

    void explore() {
        unordered_map<State,int,Hash> ids;
        auto intern=[&](State s) {
            auto [it,fresh]=ids.emplace(s,int(states.size()));
            if (fresh) states.push_back(s);
            return it->second;
        };
        intern({bit(O),bit(O)|bit({-1,0})|bit({-2,0}),0});
        for (int i=0;i<int(states.size());i++) {
            State s=states[i];
            List out;
            for (int k=0;k<3;k++) for (int j=0;j<int(moves[k].size());j++) {
                auto a=moves[k][j];
                if (a.lo<s.right-2 || (a.occupied&s.used)) continue;
                int r=max(s.right,a.hi);
                if (a.q.x<r-2) continue;
                int t=intern(update(s,a,r));
                int reward=popcount(s.hs&a.near)-(k==0);
                assert(0<=reward && reward<=6);
                out[k].push_back({t,reward,j});
            }
            physical.push_back(std::move(out));
        }
    }

    Offers offers(int i) const {
        Offers result;
        for (int k=0;k<3;k++) for (auto e:physical[i][k]) {
            int& b=result[k][cls[e.to]];
            b=max(b,e.value);
        }
        return result;
    }

    void compress() {
        for (auto s:states) cls.push_back(s.terminal());
        int n=2;
        for (;;) {
            map<vector<int>,int> ids;
            vector<int> next;
            for (int i=0;i<int(states.size());i++) {
                vector<int> sig{cls[i]};
                for (const auto& group:offers(i)) {
                    for (auto [j,v]:group) sig.push_back(8*j+v);
                    sig.push_back(-1);
                }
                next.push_back(ids.emplace(sig,int(ids.size())).first->second);
            }
            cls.swap(next);
            if (n==int(ids.size())) break;
            n=int(ids.size());
        }
        edges.resize(n);
        final.resize(n);
        vector<bool> built(n);
        for (int i=0;i<int(states.size());i++) {
            int j=cls[i];
            auto a=offers(i);
            if (!built[j]) {
                final[j]=states[i].terminal();
                for (int k=0;k<3;k++) for (auto [to,v]:a[k])
                    edges[j][k].push_back({to,v});
                built[j]=true;
            }
            assert(final[j]==states[i].terminal());
            for (int k=0;k<3;k++) {
                assert(a[k].size()==edges[j][k].size());
                for (auto e:edges[j][k]) assert(a[k].at(e.to)==e.value);
            }
        }
    }

    // Graph credits in one orientation. The finite checker calls
    // this independently of the forward traversal of a word family.
    int score(const string& w) const {
        int n=int(edges.size());
        vector<int> a(n),b(n);
        for (int i=0;i<n;i++) a[i]=final[i]?0:-1;
        for (auto x=w.rbegin();x!=w.rend();x++) {
            int k=*x=='0'?0:*x=='S'?1:2;
            for (int i=0;i<n;i++) {
                b[i]=-1;
                for (auto e:edges[i][k]) if (a[e.to]>=0)
                    b[i]=max(b[i],a[e.to]+e.value);
            }
            a.swap(b);
        }
        return a[cls[0]];
    }
};
} // namespace mobile
