// Independent replay using the LCS with the reversed complement.
// Select a largest Y run as a starting point. Do not break remaining ties.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
using namespace std;
using U = uint64_t;

int X,Y,T,R,n;
int x[7], y[7];
long long total;
int seq[100], cuts[14];

bool covers(U rev, int s) {
    // rev is the reverse of the doubled word's second lap in its low n bits.
    U mask[2] = {};
    U all=(U(1)<<n)-1;
    mask[0]=((rev<<s) | (rev>>(n-s))) & all;
    mask[1]=all ^ mask[0];
    U row=0;
    for (int i=s; i<s+n; i++) {
        U choices=mask[seq[i]] | row;
        row=choices & ~(choices-((row<<1)|1));
    }
    return __builtin_popcountll(row)>=2*T;
}

void check() {
    ++total;
    int k=0;
    U rev=0;
    for (int i=0; i<R; ++i) {
        cuts[2*i]=k;
        rev=((rev+1)<<y[i])-1;
        for (int j=0; j<y[i]; ++j,++k) seq[k]=seq[k+n]=1;
        cuts[2*i+1]=k;
        rev<<=x[i];
        for (int j=0; j<x[i]; ++j,++k) seq[k]=seq[k+n]=0;
    }
    assert(k==n);
    for (int j=0; j<2*R; ++j)
        if (covers(rev,cuts[j])) return;
    for(int i=0; i<n; ++i) cerr<<seq[i];
    cerr<<endl;
    exit(1);
}

void rec(int i, int a, int b) {
    if (i+1==R) {
        if (i && b>y[0]) return;
        x[i]=a;
        y[i]=b;
        check();
        return;
    }
    for(y[i]=b-(R-1-i); y[i]>0; --y[i]) {
        if (i && y[i]>y[0]) continue;
        if (b-y[i]>y[0]*(R-1-i)) break;
        for(x[i]=a-(R-1-i); x[i]>0; --x[i])
            rec(i+1, a-x[i], b-y[i]);
    }
}

void search(int a,int b,int t) {
    X=a; Y=b; T=t; n=a+b;
    for(R=1;R<=7;++R) {
        total=0;
        rec(0,X,Y);
        cout<<X<<" "<<Y<<" "<<T<<" "<<R<<" "<<total<<endl;
    }
}

int main() {
    search(26,16,14);
    search(27,19,16);
}
