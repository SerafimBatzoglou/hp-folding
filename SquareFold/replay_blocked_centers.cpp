// S130–132. Independent enumeration by strict positive partial sums.
// Test each rotation by reversed complement LCS, then build a compatibility graph.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;

using Mask=uint64_t;
using Words=set<string>;
long long leaves=0, calls=0, branches=0;

int left_count=15,right_count=17,threshold=26;

bool matched(const string& w) {
    ++calls;
    int n=int(w.size());
    assert(threshold<=n && n<64);
    Mask bits=0, full=(Mask(1)<<n)-1;
    for (char c:w) bits=2*bits+(c=='X');
    string ring=w+w;
    for (int first=0;first<n;++first) {
        Mask gains=0;
        for (int i=first;i<first+n;++i) {
            Mask equal=ring[i]=='X' ? full^bits : bits;
            Mask possible=gains|equal;
            gains=possible & ~(possible-((gains<<1)|1));
        }
        if (__builtin_popcountll(gains)>=threshold) return true;
        bits=((bits<<1)&full)|(bits>>(n-1));
    }
    return false;
}

void generate(string& w,int x,int y,Words& exceptions) {
    if (x==left_count && y==right_count) {
        ++leaves;
        if (!matched(w)) exceptions.insert(w);
        return;
    }
    if (x+y && right_count*x<=left_count*y) return;
    if (x<left_count) {
        w+='X';
        generate(w,x+1,y,exceptions);
        w.pop_back();
    }
    if (y<right_count) {
        w+='Y';
        generate(w,x,y+1,exceptions);
        w.pop_back();
    }
}

// Enumerate all intervals of one place in a Y or two places across
// successive Y's. A vertex records the used places and deleted letters.
struct Move {Mask slots, removed; int at;};

string apply_moves(const string& w,const Move& a,const Move& b) {
    string t;
    for (int i=0;i<int(w.size());++i) {
        if (i==a.at) t+='X';
        if (i==b.at) t+='X';
        if (!(((a.removed|b.removed)>>i)&1)) t+=w[i];
    }
    return t;
}

// All vertices of a clique above the current choice must belong to cand.
void search(const vector<Mask>& edges,Mask cand,int used,int& largest) {
    ++branches;
    largest=max(largest,used);
    while (used+__builtin_popcountll(cand)>largest) {
        int v=__builtin_ctzll(cand);
        cand&=cand-1;
        search(edges,cand&edges[v],used+1,largest);
    }
}

void check_graph(const string& w,int& largest) {
    assert(w.front()=='X');
    vector<Move> v;
    vector<int> at;
    for (int i=0;i<int(w.size());++i) if (w[i]=='Y') {
        at.push_back(i);
        at.push_back(i);
    }
    int places=2*right_count;
    assert(int(at.size())==places);
    for (int i=0;i<places;++i) for (int j=i;j<=min(i+1,places-1);++j) {
        if (at[j]-at[i]!=j-i) continue;
        Move a{(Mask(1)<<i)|(Mask(1)<<j),(Mask(1)<<at[i])|(Mask(1)<<at[j]),at[i]};
        if (!matched(apply_moves(w,a,{0,0,-1}))) v.push_back(a);
    }
    if (threshold==32) {
        // S135. Longest chain of moves on pairwise disjoint places.
        vector<int> count(v.size(),1);
        for (size_t j=0;j<v.size();++j) {
            for (size_t i=0;i<j;++i)
                if (!(v[i].slots&v[j].slots)) count[j]=max(count[j],count[i]+1);
            largest=max(largest,count[j]);
        }
        return;
    }
    int n=int(v.size());
    if (n<=largest) return;
    assert(n<64);
    vector<Mask> edge(n);
    for (int i=0;i<n;++i) for (int j=0;j<i;++j)
        if (!(v[i].slots&v[j].slots) && !matched(apply_moves(w,v[i],v[j])))
            edge[j]|=Mask(1)<<i;
    search(edge,(Mask(1)<<n)-1,0,largest);
}

int main(int argc,char** argv) {
    bool sixteen=argc==2 && string(argv[1])=="--sixteen";
    bool eleven=argc==2 && string(argv[1])=="--eleven";
    bool twelve=argc==2 && string(argv[1])=="--twelve";
    bool gaps=argc==3 && string(argv[1])=="--gaps";
    assert(argc==1 || eleven || sixteen || twelve || gaps);
    if (sixteen) {left_count=13; right_count=16; threshold=24;}
    if (eleven) {left_count=11; right_count=14; threshold=22;}
    if (twelve) {left_count=14; right_count=15; threshold=24;}
    string seed;
    Words bad;
    int centers=sixteen?24:twelve?28:27;
    if (gaps) {
        right_count=stoi(argv[2]);
        assert(19<=right_count && right_count<=21);
        left_count=64-2*right_count;
        threshold=32;
        centers=left_count+11;
        while (cin>>seed) {
            assert(count(seed.begin(),seed.end(),'X')==left_count);
            assert(count(seed.begin(),seed.end(),'Y')==right_count);
            assert(int(seed.size())==left_count+right_count && seed[0]=='X');
            ++leaves;
            if (!matched(seed)) bad.insert(seed);
        }
        assert(cin.eof() && leaves==(right_count==19?32:right_count==20?10:235));
    } else {
        generate(seed,0,0,bad);
        if (eleven) assert(leaves==178296 && leaves*25==4457400);
        else if (sixteen) assert(leaves==2340135 && leaves*29==67863915);
        else if (twelve) assert(leaves==2674440 && leaves*29==77558760);
        else assert(leaves==17678835 && leaves*32==565722720);
        cout<<leaves<<" positive rotations"<<endl;
    }
    int end=left_count+(eleven?5:gaps?2:4);
    for (int t=left_count;t<end;++t) {
        int largest=0;
        Words next;
        for (const string& w:bad) {
            check_graph(w,largest);
            for (int i=0;i<int(w.size());++i) {
                string z=w;
                z.insert(i,1,'X');
                if (matched(z)) continue;
                string smallest=z;
                for (size_t k=1;k<z.size();++k) {
                    rotate(z.begin(),z.begin()+1,z.end());
                    smallest=min(smallest,z);
                }
                next.insert(smallest);
            }
        }
        cout<<t<<" centers, "<<bad.size()<<" exceptions, "<<(gaps?"disjoint placements ":"maximum clique ")<<largest<<endl;
        if (eleven) {
            const int total=t+largest;
            assert(total<=(t==11?37:t==12?25:t==13?22:18));
        } else assert(t+largest<centers);
        bad.swap(next);
    }
    assert(bad.empty());
    cout<<"No exceptions at "<<end<<", LCS tests "<<calls<<", clique nodes "<<branches<<endl;
}
