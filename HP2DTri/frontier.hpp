// Triangular HP strip allowing two columns of backtracking. See FRONTIER.md.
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
#error "Run with assertions enabled"
#endif

namespace frontier {
using namespace std;
using Mask = uint64_t;
struct Point {
    int x, y;
    bool operator==(const Point&) const = default;
    Point operator+(Point q) const { return {x+q.x,y+q.y}; }
};

constexpr Point origin{0,0};
constexpr Point dirs[]={{1,0},{1,1},{0,1},{-1,0},{-1,-1},{0,-1}};

inline Mask cell(Point p) {
    assert(-4<=p.x && p.x<=4 && -2<=p.y && p.y<=2);
    return Mask(1) << (5*(p.x+4)+p.y+2);
}
inline Mask translate(Mask m,int dx) {
    return dx>=0 ? m>>(5*dx) : m<<(-5*dx);
}
inline Mask since(int x) {
    return ~Mask(0)<<(5*(x+4));
}

// Coordinates are relative in x only. Height is always absolute.
struct State {
    Mask hs, used;
    int right, y;
    bool operator==(const State&) const = default;
};
struct Hash {
    size_t operator()(State s) const {
        auto b=s.used*10000019+s.hs*3359+s.right*47+s.y;
        return b^(b>>24);
    }
};

struct Action {
    Point target, a, b;        // a,b are the first and last P when long
    Mask used, neighbors;
    int lo, hi, sign;
};
struct Edge {
    int to, value;
    int action=-1;            // set on physical edges
};
using Arcs = array<vector<Edge>,3>;
using Offers = array<map<int,int>,3>;

struct Graph {
    array<array<vector<Action>,3>,3> actions;
    vector<State> states;
    vector<Arcs> physical, edges;
    vector<int> cls;
    vector<bool> final;

    const bool flexible;
    explicit Graph(bool useFlexible=false):flexible(useFlexible) {
        enumerateActions();
        enumerateStates();
        if (flexible) addDense();
        compress();
    }

    void enumerateActions() {
        for (int y=-1;y<=1;y++) {
            Point p{0,y};
            auto add=[&](int flag,Point q,Point a,Point b,Mask ps,int extraX=0,int sign=0) {
                if (q==p || abs(q.y)>1 || q.x< -2) return;
                if (ps&(cell(q)|cell(p))) return;
                Mask near=0;
                for (auto d:dirs) near|=cell(q+d);
                int lo=min({0,q.x,a.x,b.x,extraX});
                int hi=max({0,q.x,a.x,b.x,extraX});
                actions[1+y][flag].push_back({q,a,b,ps|cell(q),near,lo,hi,sign});
            };
            for (auto d:dirs) {
                auto a=p+d;
                add(0,a,origin,origin,0);
                if (!a.y && !flexible) continue;
                for (auto v:dirs) {
                    auto b=a+v;
                    add(1,b,a,origin,cell(a));
                    if (abs(b.y)>2) continue;
                    for (int sign:{1,-1}) {
                        if (!flexible && (a.y*sign<=0 || b.y*sign<=0)) continue;
                        auto pillar=[&](Point v) {
                            Mask result=0;
                            for (;abs(v.y)<=2;v.y+=sign) result|=cell(v);
                            return result;
                        };
                        Mask ps=pillar(a)|pillar(b);
                        int extra=0;
                        if (a.x==b.x) {
                            extra=a.x+sign;
                            int y=sign>0 ? max(a.y,b.y) : min(a.y,b.y);
                            ps|=pillar({extra,y});
                        }
                        for (auto e:dirs) add(2,b+e,a,b,ps,extra,sign);
                    }
                }
            }
        }
    }

    // These extra restrictions are optional losses of choice.
    bool compact(Mask used,int oldRight,int nextRight) const {
        if (!flexible) {
            for (int x=oldRight-2;x<nextRight-2;x++)
                if (!(used&cell({x,0}))) return false;
        }
        for (int x=oldRight-2;x<=nextRight;x++)
            for (int sign:{-1,1})
                if ((used&cell({x,2*sign})) && !(used&cell({x,sign})))
                    return false;
        return true;
    }

    void enumerateStates() {
        unordered_map<State,int,Hash> ids;
        auto intern=[&](State s) {
            auto [pos,added]=ids.emplace(s,int(states.size()));
            if (added) states.push_back(s);
            return pos->second;
        };
        intern({cell(origin),cell(origin)|cell({-1,0})|cell({-2,0}),0,0});
        if (flexible) intern(denseExit());
        for (int i=0;i<int(states.size());i++) {
            auto s=states[i];
            Arcs out;
            for (int f=0;f<3;f++) {
                const auto& list=actions[1+s.y][f];
                for (int j=0;j<int(list.size());j++) {
                    auto a=list[j];
                    int right=max(s.right,a.hi), dx=a.target.x;
                    if (a.lo<s.right-2 || dx<right-2 || (a.used&s.used)) continue;
                    if (!compact(a.used|s.used,s.right,right)) continue;
                    Mask h=translate((s.hs|cell(a.target))&since(right-3),dx);
                    Mask u=translate((s.used|a.used)&since(right-2),dx);
                    int target=intern({h,u,right-dx,a.target.y});
                    int gain=popcount(s.hs&a.neighbors)-(f==0);
                    assert(0<=gain && gain<=6);
                    out[f].push_back({target,gain,j});
                }
            }
            physical.push_back(std::move(out));
        }
    }

    // End of a pair of four-high columns. Block the last three
    // columns completely and remember just the three H rows.
    static State denseExit() {
        Mask h=0,u=0;
        for (int x=-2;x<=0;x++) for (int y=-2;y<=2;y++) {
            u|=cell({x,y});
            if (abs(y)<=1) h|=cell({x,y});
        }
        return {h,u,0,-1};
    }

    // Actions -1 through -8 record successive steps of one complete
    // block. Only its total of 11 (12 on a repeat) is used.
    void addDense() {
        assert(states.at(1)==denseExit());
        int end=int(states.size());
        Arcs exits=physical[1];
        physical.push_back(std::move(exits));
        states.push_back(denseExit());
        int dest=end;
        for (int j=7;j>=1;j--) {
            int i=int(states.size());
            states.push_back({0,0,1,0}); // nonterminal dummy
            physical.emplace_back();
            physical[i][0].push_back({dest,1+(j>=5),-1-j});
            dest=i;
        }
        for (int i=0;i<=end;i++) {
            State s=states[i];
            if (!s.right && s.y==-1 && (s.hs&cell({0,1})) && (s.hs&cell(origin)))
                physical[i][0].push_back({dest,1+(i==end),-1});
        }
    }

    Offers offers(int i) const {
        Offers result;
        for (int k=0;k<3;k++)
            for (auto e:physical[i][k]) {
                auto& v=result[k][cls[e.to]];
                v=max(v,e.value);
            }
        return result;
    }

    // Only identical terminal status and identical maximum transition
    // values per target class can survive in a common class.
    void compress() {
        for (State s:states) cls.push_back(s.right==0);
        int n=2;
        while (true) {
            map<vector<int>,int> signatures;
            vector<int> next;
            for (int i=0;i<int(states.size());i++) {
                vector<int> key{cls[i]};
                for (auto& table:offers(i)) {
                    for (auto [j,v]:table) key.push_back(8*j+v);
                    key.push_back(-1);
                }
                next.push_back(signatures.emplace(key,int(signatures.size())).first->second);
            }
            cls.swap(next);
            if (n==int(signatures.size())) break;
            n=int(signatures.size());
        }
        edges.resize(n);
        final.resize(n);
        vector<bool> done(n);
        for (int i=0;i<int(states.size());i++) {
            int j=cls[i];
            auto t=offers(i);
            if (done[j]) {
                assert(final[j]==(states[i].right==0));
                for (int f=0;f<3;f++) {
                    assert(t[f].size()==edges[j][f].size());
                    for (auto e:edges[j][f]) assert(t[f].at(e.to)==e.value);
                }
            } else {
                final[j]=states[i].right==0;
                for (int f=0;f<3;f++)
                    for (auto [to,v]:t[f]) edges[j][f].push_back({to,v});
                done[j]=true;
            }
        }
    }
};

} // namespace frontier
