// S130–132. Check the circles left by center_circles --blocked, --twelve or --sixteen.
// Each bit of a row is one possible start of a cyclic interval.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>

using namespace std;
using Bits = uint64_t;
using Words = set<string>;
long long tests=0, paths=0, branches=0;

int target=13;

bool enough(const string& s) {
    ++tests;
    int n=int(s.size());
    assert(n>=2*target && n<64);
    Bits letters=0, mask=(Bits(1)<<n)-1;
    for (int i=0;i<n;++i) if (s[i]=='X') letters|=Bits(1)<<i;
    auto shift=[n](Bits v){return (v>>1)|((v&1)<<(n-1));};
    using Row=array<Bits,17>;
    Row prev={mask}, last=prev;
    Bits end=letters;
    for (int k=2;k<=n;++k) {
        end=shift(end);
        Bits opposite=letters^end;
        Row next={mask};
        for (int j=1;j<=min(k/2,target);++j)
            next[j]=last[j]|shift(last[j])|(opposite&shift(prev[j-1]));
        if (next[target]) return true;
        prev=last;
        last=next;
    }
    return false;
}

string canonical(const string& s) {
    string t=s+s, best=s;
    for (size_t i=1;i<s.size();++i) if (t.compare(i,s.size(),best)<0)
        best=t.substr(i,s.size());
    return best;
}

// A Y token at i gets two places 2i,2i+1 even if it is a singleton.
// A center takes one place, or the last and first of consecutive tokens.
struct Block { int lo,hi; };
string replace_blocks(const string& s, initializer_list<Block> chosen) {
    string out;
    int start=0;
    for (Block b:chosen) {
        if (start<b.lo/2) out+=s.substr(start,b.lo/2-start);
        out+='X';
        start=b.hi/2+1;
    }
    return out+s.substr(start);
}

int bound(const string& s,int need,bool single) {
    assert(s.front()=='X');
    vector<Block> e;
    for (int i=0;i<int(s.size());++i) if (s[i]=='Y') {
        if (!enough(replace_blocks(s,{{2*i,2*i}}))) {
            e.push_back({2*i,2*i});
            e.push_back({2*i+1,2*i+1});
        }
        Block across{2*i+1,2*i+2};
        if (i+1<int(s.size()) && s[i+1]=='Y' && !enough(replace_blocks(s,{across})))
            e.push_back(across);
    }
    if (single) {
        // S135. These one- or two-place intervals are already sorted
        // by right endpoint. Earliest finish maximizes disjoint count.
        int last=-1, total=0;
        for (Block b:e) if (b.lo>last) {
            ++total;
            last=b.hi;
        }
        return total;
    }
    // A compatible set in increasing order is also a path.
    int n=int(e.size()), best=0;
    vector<int> dp(n,1);
    for (int j=0;j<n;++j) {
        for (int i=0;i<j;++i)
            if (dp[i]+1>dp[j] && e[i].hi<e[j].lo &&
                !enough(replace_blocks(s,{e[i],e[j]}))) dp[j]=dp[i]+1;
        best=max(best,dp[j]);
    }
    if (best<need) return best;
    ++paths;
    // In the few remaining circles impose compatibility with every earlier block.
    best=0;
    vector<Block> chosen;
    auto visit=[&](auto& self,int begin)->void {
        ++branches;
        best=max(best,int(chosen.size()));
        for (int j=begin;j<n && int(chosen.size())+n-j>best;++j) {
            if (!chosen.empty() && chosen.back().hi>=e[j].lo) continue;
            bool ok=true;
            for (Block a:chosen)
                if (enough(replace_blocks(s,{a,e[j]}))) {ok=false;break;}
            if (!ok) continue;
            chosen.push_back(e[j]);
            self(self,j+1);
            chosen.pop_back();
        }
    };
    visit(visit,0);
    return best;
}

int main(int argc,char** argv) {
    bool sixteen=argc==2 && string(argv[1])=="--sixteen";
    bool eleven=argc==2 && string(argv[1])=="--eleven";
    bool twelve=argc==2 && string(argv[1])=="--twelve";
    bool gaps=argc==3 && string(argv[1])=="--gaps";
    assert(argc==1 || eleven || sixteen || twelve || gaps);
    if (sixteen || twelve) target=12;
    int x0=sixteen?13:twelve?14:15, y0=sixteen?16:twelve?15:17;
    int centers=sixteen?24:twelve?28:27;
    if (eleven) { x0=11; y0=14; target=11; }
    if (gaps) {
        target=16;
        y0=stoi(argv[2]);
        assert(19<=y0 && y0<=21);
        x0=64-2*y0;
        centers=x0+11;
    }
    Words bad;
    string s;
    int rows=0;
    while (cin>>s) {
        assert(count(s.begin(),s.end(),'X')==x0 && count(s.begin(),s.end(),'Y')==y0 && int(s.size())==x0+y0);
        ++rows;
        if (!enough(s)) bad.insert(canonical(s));
    }
    assert(cin.eof());
    if (gaps) assert(rows==(y0==19?32:y0==20?10:235));
    else assert(rows==(eleven?69768:sixteen?64890:twelve?25128:63261));
    int end=x0+(eleven?5:gaps?2:4);
    for (int t=x0;t<end;++t) {
        if (eleven) {
            constexpr int required[]={38,26,23,19,19};
            centers=required[t-x0];
        }
        Words next;
        int high=0;
        for (const string& w:bad) {
            int h=bound(w,centers-t,gaps);
            assert(t+h<centers);
            high=max(high,h);
            for (size_t j=0;j<w.size();++j) if (w[j]=='Y') {
                // One insertion per gap between consecutive Y's, including an empty gap.
                string v=w.substr(0,j)+'X'+w.substr(j);
                if (!enough(v)) next.insert(canonical(v));
            }
        }
        cout<<t<<" free, "<<bad.size()<<" circles, upper bound "<<high<<endl;
        bad.swap(next);
    }
    assert(bad.empty());
    cout<<end<<" free, 0 circles. Tests "<<tests<<", path refinements "<<paths
        <<", search nodes "<<branches<<endl;
}
