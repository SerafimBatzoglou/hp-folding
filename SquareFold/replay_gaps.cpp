// S135. Generate partitions of y, then assign the lengths of the center
// runs one horizontal layer at a time. Discard only explicit matchings.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

namespace {
int y, goal, runs, n;
int lengths[64];
long long arrangements, probes, exceptions;

// The interval [l,r] has endpoints of remaining lengths a,b.
// Budget c is the number of unmatched centers allowed, d that of
// unmatched doubles. Even indices are centers. Equal colors permit a
// choice of which end run to discard. No negative result is assumed exact.
bool pair_ends(int l,int r,int a,int b,int c,int d,int needed) {
    while (l<r) {
        if ((l^r)&1) {
            int k=min(a,b);
            if (k>=needed) return true;
            needed-=k;
            a-=k;
            b-=k;
            if (!a) a=lengths[++l];
            if (!b) b=lengths[--r];
        } else {
            int budget=(l&1)?d:c;
            if (min(a,b)>budget) return false;
            if (a<=b) {
                if (pair_ends(l+1,r,lengths[l+1],b,c-((l&1)?0:a),d-((l&1)?a:0),needed))
                    return true;
                if (b>budget) return false;
                ((l&1)?d:c)-=b;
                b=lengths[--r];
            } else {
                if (pair_ends(l,r-1,a,lengths[r-1],c-((l&1)?0:b),d-((l&1)?b:0),needed))
                    return true;
                if (a>budget) return false;
                ((l&1)?d:c)-=a;
                a=lengths[++l];
            }
        }
    }
    return false;
}

bool witnessed(int x) {
    ++probes;
    for (int i=0;i<n;i++) {
        int j=i+n-1;
        if (pair_ends(i,j,lengths[i],lengths[j],x-16,y-16,16)) return true;
    }
    return false;
}

// Candidates for another token in this layer are exactly the runs
// extended one layer below. A skipped run never grows again.
void layer(int left,unsigned eligible,unsigned next) {
    while (eligible) {
        unsigned bit=eligible&-eligible;
        eligible-=bit;
        int i=2*__builtin_ctz(bit);
        ++lengths[i];
        ++lengths[n+i];
        int x=goal-left+1;
        if (x<20 || !witnessed(x)) {
            if (left==1) {
                ++exceptions;
                for (int k=0;k<n;k++) cout<<string(lengths[k],(k&1)?'Y':'X');
                cout<<'\n';
            } else {
                layer(left-1,eligible,next|bit);
            }
        }
        --lengths[i];
        --lengths[n+i];
    }
    if (next) layer(left,next,0);
}

void permute(vector<int> part) {
    int pair=part[0]+(runs>1?part[1]:0);
    int three=pair+(runs>2?part[2]:0);
    if (y==19 && pair<10) return;
    if (y==20 && runs>8 && pair<9) return;
    if (y==21 && runs>8 && pair<10 && three<12) return;
    // Fix a largest gap, minimizing the rest up to dihedral symmetry.
    reverse(part.begin()+1,part.end());
    do {
        vector<int> v=part;
        bool keep=true;
        for (int k=0;k<2*runs;k++) {
            if (k==runs) reverse(v.begin(),v.end());
            if (v[0]==part[0] && v<part) {keep=false;break;}
            rotate(v.begin(),v.begin()+1,v.end());
        }
        if (!keep) continue;
        ++arrangements;
        for (int j=0;j<runs;j++) {
            lengths[2*j]=lengths[n+2*j]=1;
            lengths[2*j+1]=lengths[n+2*j+1]=part[j];
        }
        layer(goal-runs,(1u<<runs)-1,0);
    } while (next_permutation(part.begin()+1,part.end()));
}

void partitions(vector<int>& p,int rest,int cap) {
    int more=runs-int(p.size());
    if (!more) {
        if (!rest) permute(p);
        return;
    }
    for (int i=min(cap,rest-more+1);i*more>=rest;i--) {
        p.push_back(i);
        partitions(p,rest-i,i);
        p.pop_back();
    }
}
}

int main(int argc,char** argv) {
    assert(argc==4);
    y=atoi(argv[1]);
    goal=64-2*y;
    int lo=atoi(argv[2]),hi=atoi(argv[3]);
    assert(y>=19 && y<=21 && lo>=1 && hi<=13 && lo<=hi);
    for (runs=lo;runs<=hi;runs++) {
        n=2*runs;
        arrangements=probes=exceptions=0;
        vector<int> p;
        partitions(p,y,y);
        cout.flush();
        cerr<<y<<" doubles, "<<runs<<" runs, "<<arrangements<<" arrangements, "
            <<probes<<" tests, "<<exceptions<<" candidates"<<endl;
    }
}
