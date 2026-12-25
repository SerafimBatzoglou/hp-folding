// Candidate generation only. Lean proves every chosen path on every
// allowed completion. For each line read a target, leaf budget (0 for
// unlimited), and circular coloring. A dash means no witness proposed.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>

namespace {
constexpr int limit = 58, bound = limit*2;
enum Mode { stop, link, low, swapArms, slide };
const char *name[] = {"stop", "link", "low", "swap", "slide"};
struct At {
    int value = -1000, i = 0, j = 0;
};
struct Trace {
    int x = 0, y = 0, tail = 0;
    Mode mode = stop;
};
struct Cell {
    At best[2][2];
    At fixed[2];
    Trace trace[2];
};
Cell table[bound][bound];
int n, target, budget, leaves;
bool residual = false;
int color[bound], unit[limit];

At better(At a, At b) { return a.value >= b.value ? a : b; }
At query(int i, int j, int bit, int free) {
    return i < j ? table[i][j].best[bit][free] : At{};
}

std::string path() {
    for (int span=1; span<n; ++span) {
        for (int i=0; i+span<2*n; ++i) {
            const int j=i+span;
            Cell &c=table[i][j];
            for (int bit : {0,1})
                for (int f : {0,1})
                    c.best[bit][f]=better(query(i+1,j,bit,f),query(i,j-1,bit,f));
            const int p=color[i], q=color[j];
            if (p==q) continue;
            const int l=unit[i%n], r=unit[(j-1)%n];
            const int a=i+1+(l!=0), b=j-1-(r!=0);
            for (int f : {0,1}) {
                At &top=c.fixed[f];
                Trace &t=c.trace[f];
                top={int(span>1 || l==0),i,j};
                t=Trace{};
                auto take=[&](At child, Mode move, int tail, int bonus) {
                    const int price=1+bonus+child.value;
                    if (price>top.value) {
                        top.value=price;
                        t={child.i,child.j,tail,move};
                    }
                };
                take(query(i+1,j-1,p,f),link,f,0);
                take(query(a,b,q,1),low,1,0);
                if (f) {
                    take(query(i+1,j-1,p,0),slide,0,1);
                    take(query(a,b,q,0),swapArms,0,2);
                    take(query(a,j-1,q,0),swapArms,0,1);
                    take(query(i+1,b,q,0),swapArms,0,1);
                    take(query(i+1,j-1,q,0),swapArms,0,0);
                }
                if (l==1 && r==1 && span>=3) {
                    assert(color[i+1]==q && color[j-1]==p);
                    take(table[i+1][j-1].fixed[1],swapArms,1,0);
                }
                c.best[p][f]=better(c.best[p][f],top);
            }
            if (i>=n || c.fixed[1].value-int(span==n-1 && unit[j%n]!=0)<target) continue;
            std::string s="(.leaf ⟨"+std::to_string(i)+","+std::to_string(j%n)+",";
            int x=i, y=j, f=1, count=0;
            while (true) {
                const auto t=table[x][y].trace[f];
                if (t.mode==stop) break;
                if (count>1) s+=",";
                s+="⟨.";
                s+=name[t.mode];
                s+=","+std::to_string(t.x%n)+","+std::to_string(t.y%n)+"⟩";
                if (count++==0) s+=",[";
                x=t.x; y=t.y; f=t.tail;
            }
            assert(count>0);
            return s+"]⟩)";
        }
    }
    return "";
}

[[maybe_unused]] std::string tree() {
    if (budget && leaves>=budget) return "";
    auto hit=path();
    if (!hit.empty()) { ++leaves; return hit; }
    int split=0;
    while (split<n && unit[split]!=-1) ++split;
    if (split==n) {
        if (std::all_of(unit,unit+n,[](int x){return x==1;})) return ".impossible";
        if (residual) {
            std::string gaps;
            for (int i=0; i<n; ++i)
                gaps += color[i]==color[i+1] ? '0' : unit[i] ? '1' : '3';
            return "#"+gaps;
        }
        return "";
    }
    // A split needs at least one leaf (or impossibility) per child.
    // For projections we can abort a failed probe. A concrete bad
    // completion has no winning descendant on that branch.
    if (budget) {
        if (leaves+1 >= budget) return "";
        for (int bit : {1,0}) {
            std::array<int,limit> saved;
            std::copy(unit, unit+n, saved.begin());
            for (int i=0; i<n; ++i) if (unit[i]<0) unit[i]=bit;
            bool fail=!(bit && std::all_of(unit,unit+n,[](int x){return x==1;}))
                && path().empty();
            std::copy(saved.begin(),saved.begin()+n,unit);
            if (fail) return "";
        }
    }
    // Prefer a split that settles both children, then one child.
    int best=0;
    for (int i=split;i<n;++i) if (unit[i]==-1) {
        unit[i]=1;
        int count=!path().empty();
        unit[i]=0;
        count+=!path().empty();
        unit[i]=-1;
        if (count>best) { best=count; split=i; }
        if (count==2) break;
    }
    unit[split]=1;
    auto yes=tree();
    unit[split]=0;
    auto no=yes.empty() ? "" : tree();
    unit[split]=-1;
    if (no.empty()) return "";
    return "(.branch "+std::to_string(split)+" "+yes+" "+no+")";
}
} // namespace

#ifndef SQUARE_FOLD_PATHS_ONLY
int main(int argc, char **argv) {
    if (argc == 2 && std::string(argv[1]) == "--residual") residual = true;
    else if (argc != 1) return 2;
    std::string input;
    while (std::cin>>target>>budget>>input) {
        n=int(input.size());
        assert(n>=2 && n<=limit && target>1 && budget>=0);
        for (int i=0;i<n;++i) {
            assert(input[i]=='0'||input[i]=='1');
            color[i]=color[i+n]=input[i]-'0';
            unit[i]=input[i]==input[(i+1)%n] ? 0 : -1;
        }
        leaves=0;
        auto t=tree();
        std::cout<<(t.empty() ? "-" : t)<<std::endl;
    }
}
#endif
