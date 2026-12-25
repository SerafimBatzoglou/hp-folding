// S128. Generate binary necklaces by period, then use reversed-complement LCS.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;

using Words = set<string>;
using U = uint64_t;
constexpr int n=36;
int digit[2*39+1];
long long tested=0, represented=0;
Words initial;

bool reaches(int length, U bits) {
    assert(2<=length && length<=39);
    const U mask=(U(1)<<length)-1;
    for (int s=0; s<length; ++s) {
        U row=0;
        U matches[2]={bits,bits^mask};
        for (int i=1+s; i<=length+s; ++i) {
            U b=matches[digit[i]]|row;
            row=b & ~(b-((row<<1)|1));
        }
        if (__builtin_popcountll(row)>=28) return true;
        bits=((bits<<1)&mask)|(bits>>(length-1));
    }
    return false;
}

void necklace(int t, int p, int need, U bits) {
    if (need<0 || need>n+1-t) return;
    if (t==n+1) {
        if (n%p) return;
        // Verify minimal rotation and the orbit length at each leaf.
        U rot=bits;
        int first_equal=n;
        for (int j=1; j<n; ++j) {
            rot=((rot<<1)&((U(1)<<n)-1))|(rot>>(n-1));
            assert(rot>=bits);
            if (rot==bits) {
                first_equal=j;
                break;
            }
        }
        assert(first_equal==p);
        ++tested;
        represented+=p;
        if (reaches(n,bits)) return;
        string s;
        for (int i=1; i<=n; ++i) s+=digit[i]?'Y':'X';
        assert(initial.insert(s).second);
        return;
    }
    int ref=digit[t-p];
    for (int d=ref; d<=1; ++d) {
        digit[t]=digit[t+n]=d;
        necklace(t+1,d==ref?p:t,need-d,(bits<<1)|d);
    }
}

string rotate_min(const string& s) {
    string out=s;
    for (size_t i=1; i<s.size(); ++i) out=min(out,s.substr(i)+s.substr(0,i));
    return out;
}

Words insert_letter(const Words& before, char c) {
    Words rest;
    for (const string& s:before) for (size_t i=0; i<s.size(); ++i) {
        string t=s.substr(0,i)+c+s.substr(i);
        U code=0;
        int length=int(t.size());
        for (int j=1; j<=length; ++j) {
            int d=t[j-1]=='Y';
            digit[j]=digit[j+length]=d;
            code=(code<<1)|d;
        }
        if (!reaches(length,code)) rest.insert(rotate_min(t));
    }
    return rest;
}

// Direct interval maximization for the replacement of a single Y unit.
int best(const vector<int>& w) {
    int m=int(w.size()), val=0;
    int d[40][41]={};
    for (int j=2;j<=m;++j) for (int i=0;i<m;++i) {
        int a=(i+1)%m, b=(i+j-1)%m;
        d[i][j]=max(d[i][j-1],d[a][j-1]);
        if (w[i]*w[b]<0)
            d[i][j]=max(d[i][j],d[a][j-2]+2-w[i]*w[b]);
        val=max(val,d[i][j]);
    }
    return val;
}

int main() {
    necklace(1,1,18,0);
    assert(represented==9075135300LL && tested==252088496);
    cout << "necklaces " << tested << ", labeled words " << represented
         << ", exceptions " << initial.size() << endl;
    Words small=insert_letter(initial,'Y');
    int maxruns=0;
    for (const string& s:small) {
        int r=0;
        for (size_t i=0;i<s.size();++i) r+=s[i]=='X' && s[(i+1)%s.size()]=='Y';
        maxruns=max(r,maxruns);
    }
    assert(maxruns<=8);
    cout << "18,19 " << small.size() << ", max runs " << maxruns << endl;
    Words equal=insert_letter(small,'X');
    int cases=0, low=100;
    for (const string& s:equal) {
        int gaps=0;
        for (int i=0;i<38;++i) {
            if (s[i]!='Y' || s[(i+37)%38]!='X' || s[(i+1)%38]!='X') continue;
            ++gaps;
            for (int single=0;single<38;++single) if (s[single]=='Y') {
                for (int mode=0;mode<3;++mode) {
                    vector<int> w;
                    for (int j=1;j<38;++j) {
                        int u=(i+j)%38;
                        if (s[u]=='Y') w.push_back(u==single?-1:-2);
                        else w.push_back(1+(mode==1 && j==1)+(mode==2 && j==37));
                    }
                    if (!mode) w.push_back(1);
                    low=min(low,best(w));
                    ++cases;
                }
            }
        }
        cout << s << " single Y gaps " << gaps << endl;
        assert(gaps>=5);
    }
    assert(equal.size()==2 && cases==627 && low>=54);
    cout << "replacement cases " << cases << ", minimum " << low << endl;
    Words larger=insert_letter(equal,'X');
    assert(larger.empty());
    // Interchange X and Y after adding two Y's to the 18,19 circles.
    Words mid=insert_letter(small,'Y');
    Words last=insert_letter(mid,'Y');
    assert(last.empty());
    cout << "20,19 " << larger.size() << ", 18,20 " << mid.size()
         << ", 18,21 " << last.size() << endl;
}
