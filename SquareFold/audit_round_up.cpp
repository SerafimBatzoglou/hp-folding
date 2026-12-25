// Independent finite proof for rounding with a switch and with a spare Y.
// No Python tables, equivalence-class minimization, or matrix pruning.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;

enum Face { H, Clear, Vertical, Open, Right };
constexpr int bad = -1000;
using Summary = array<int, 12>;
using Key = tuple<Face, int, string>;
using List = map<Key, int>;
using State = array<List, 4>;

// Either save the unused part of this prefix, or take one X and recurse.
// The symbols in g are 'o' (odd switch), 'a' (two), 'b' (at least four).
void consume(List& out, Face f, int x, const string& g, int z) {
    if (x <= 1 && int(g.size()) <= x+2 && z >= -4-4*x) {
        int allowed = z;
        while (allowed > 3) allowed -= 2;
        auto [it, fresh] = out.emplace(Key(f,x,g), allowed);
        if (!fresh) it->second = max(it->second, allowed);
    }
    if (g.empty() || !x) return;
    bool turn = g.front() == 'o';
    bool close = g.front() == 'a';
    auto go = [&](int used, Face t, int gain) {
        consume(out, t, x-1, g.substr(used), z+2*gain);
    };
    // A single using the first or the second partner.
    for (int k = 1; k <= min(2, int(g.size())); ++k) {
        bool two = close && k == 1;
        if (f == Open) go(k, Clear, 1);
        else if (f == Vertical) {
            if (!turn) go(k, two ? Clear : H, 1);
            else if (k == 2) go(k, Clear, 1);
        } else {
            go(k, two && f != Clear ? Right : Clear, 1);
            if (f == Clear) go(k, two ? Right : H, turn ? 3 : 2);
        }
    }
    // Use two of the first two or three, always ending at the last
    // consumed Y. Deciding by the dropped index is independent of the
    // indexing used in the streaming Python proof.
    for (int drop : {-1,0,1}) {
        int take = 2 + (drop>=0);
        if (int(g.size())<take) continue;
        bool near = drop!=0 && close;
        bool pair = drop!=1 && g[take-1]=='a';
        if (f == Open || (turn && f == Vertical)) go(take, pair ? Right : H, 2);
        else if (f == Vertical) {
            if (near || pair) go(take, Vertical, 2);
        } else {
            if (!turn && (near || f != H)) go(take, pair ? Right : H, 2);
            if (!near) go(take, Vertical, 2);
        }
    }
}

State feed(const State& before, const string& next) {
    State after;
    for (int i=0; i<4; ++i) {
        for (auto& [k,z] : before[i]) {
            auto& [f,x,g] = k;
            consume(after[i], f, x+1, g+next, z-2-int(next.size()));
        }
    }
    return after;
}

Summary output(const State& a) {
    Summary M;
    M.fill(bad);
    for (int i=0; i<4; ++i) {
        for (auto& [k,z] : a[i]) {
            auto& [face,x,g] = k;
            if (x || g.size()>1 || face==Open) continue;
            int p = 3*i + (face==Vertical ? 2 : 0);
            M[p] = max(M[p], z);
            if (face==Clear) M[p+1] = max(M[p+1],z);
        }
    }
    return M;
}

using Map = vector<int>;
using Table = array<array<int,4>, 2>;
using Label = pair<int,int>;

void spare() {
    // The C++ version tracks the number of odd clusters modulo two and
    // whether any odd cluster has occurred. Process each cluster in full.
    using Step = tuple<List,bool,bool>;
    List open;
    open[Key(Open,0,"")] = 0;
    vector<Step> todo = {{open,false,false}};
    set<Step> visited = {todo.front()};
    int tested = 0;
    auto add = [](const List& src,string g) {
        List next;
        for (const auto& [key,z] : src) {
            const auto& [face,n,w] = key;
            consume(next,face,n+1,w+g,z-2-int(g.size()));
        }
        return next;
    };
    for (size_t j=0; j<todo.size(); ++j) {
        auto [src,had,parity] = todo[j];
        for (bool odd : {false,true}) {
            string start = j ? "b" : "o";
            List row;
            if (odd && !had) {
                for (const auto& [key,z] : src) {
                    const auto& [face,n,w] = key;
                    row[Key(face,n,w+start)] = z-1;
                }
            } else row=add(src,odd ? start : start+"a");
            bool present=had || odd, now=parity!=odd;
            set<List> local;
            while (local.insert(row).second) {
                ++tested;
                if (present && !now) {
                    bool success=false;
                    for (const auto& [key,z] : row) {
                        const auto& [face,n,w] = key;
                        if (n==0 && w.size()<=1 && z>=0 && face!=Open)
                            success=true;
                    }
                    assert(success);
                }
                Step item(row,present,now);
                if (visited.insert(item).second) todo.push_back(item);
                row=add(row,"aa");
            }
        }
    }
    cout << "spare states " << todo.size() << ", extensions " << tested << endl;
}

int main() {
    spare();
    State start;
    for (int i=0; i<4; ++i) start[i][Key(Face(i),0,"")] = 0;
    map<State,int> ids;
    vector<State> list;
    auto intern = [&](const State& s) {
        auto [it, fresh] = ids.emplace(s, int(list.size()));
        if (fresh) list.push_back(s);
        return it->second;
    };
    // Read entire short clusters. Once extension by two more partners
    // revisits a state, every later cluster length has already been covered
    // from this starting state. Global cluster maps are constructed below.
    intern(start);
    vector<array<int,3>> trans;
    for (size_t i=0; i<list.size(); ++i) {
        State t = list[i];
        trans.push_back({intern(feed(t, i ? "b" : "o")),
                         intern(feed(t, i ? "ba" : "oa")),
                         i ? intern(feed(t,"aa")) : -1});
    }
    int n = int(list.size());
    set<Map> maps;
    for (int kind=0; kind<2; ++kind) {
        Map m;
        for (auto a : trans) m.push_back(a[kind]);
        while (maps.insert(m).second) {
            for (int& j : m) {
                assert(j>0 && j<n);
                j = trans[j][2];
            }
        }
    }
    map<Summary,int> number;
    vector<Summary> rows;
    Map codes;
    for (auto& a : list) {
        Summary m = output(a);
        auto [p, fresh] = number.emplace(m,int(rows.size()));
        if (fresh) rows.push_back(m);
        codes.push_back(p->second);
    }
    cout << "unreduced states " << n << ", summaries " << rows.size()
         << ", cluster rules " << maps.size() << endl;

    // A residual vector gives the output from EVERY starting state
    // after reading the reversal of the current cluster word.
    vector<Map> reverse = {codes};
    map<Map,int> rids = {{codes,0}};
    vector<vector<int>> rt;
    for (size_t a=0; a<reverse.size(); ++a) {
        vector<int> row;
        for (auto& m : maps) {
            Map next;
            for (int j : m) next.push_back(reverse[a][j]);
            auto [it,fresh] = rids.emplace(next,int(reverse.size()));
            if (fresh) reverse.push_back(std::move(next));
            row.push_back(it->second);
        }
        rt.push_back(std::move(row));
    }
    vector<Label> queue = {{0,0}};
    vector<vector<bool>> seen(n,vector<bool>(reverse.size()));
    set<Label> types;
    for (size_t i=0; i<queue.size(); ++i) {
        auto [p,r] = queue[i];
        int letter = 0;
        for (auto& m : maps) {
            int s = m[p], t = rt[r][letter++];
            if (seen[s][t]) continue;
            seen[s][t] = true;
            queue.emplace_back(s,t);
            types.emplace(codes[s],reverse[t][0]);
        }
    }
    cout << "reversed vectors " << reverse.size() << ", product states "
         << queue.size() << ", pairs " << types.size() << endl;

    // Use every matrix pair. Gains below -6 can be dropped and gains above
    // four can be rounded down. No matrix-entry dominance test is used.
    Table root = {{{bad,bad,bad,0},{0,0,0,bad}}};
    vector<Table> todo = {root};
    set<Table> checked = {root};
    int least = 100;
    for (size_t a=0; a<todo.size(); ++a) {
        Table before = todo[a];
        for (auto [left,right] : types) {
            Table after;
            for (auto& row : after) row.fill(bad);
            for (int i=0; i<4; ++i) {
                for (int j=0; j<3; ++j) {
                    auto push = [](int& dst,int src,int gain) {
                        if (src==bad || gain==bad || src+gain < -6) return;
                        dst = max(dst,min(4,src+gain));
                    };
                    push(after[0][j], before[0][i], rows[left][3*i+j]);
                    push(after[1][i], before[1][j], rows[right][3*i+j]);
                }
            }
            int best = after[1][Open];
            for (int j=0; j<3; ++j) best=max(best, after[0][j]);
            if (a) {
                assert(best>=0);
                least = min(least,best);
            }
            if (checked.insert(after).second) todo.push_back(after);
        }
    }
    cout << "chain states " << todo.size() << ", transitions "
         << todo.size()*types.size() << ", least balance " << least << endl;
}
