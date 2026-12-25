// Minimize the capacity score on balanced circular color orders.
// Dynamic program on the original sites, without duplicating any X.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <string>
using namespace std;

static int d[60][60];

int capacity(const string& word) {
    const int n = (int)word.size();
    const string a = word + word;
    int best = 0;
    for (int i = 2*n-1; i >= 0; --i) {
        for (int j = i+1; j < min(i+n, 2*n); ++j) {
            int z = max(d[i+1][j], d[i][j-1]);
            if (a[i] != a[j]) {
                z = max(z, 1 + d[i+1][j-1]);
                if (a[i] == '0') {
                    int k=j-1;
                    while (k>i && a[k]!='1') --k;
                    if (k>i) z=max(z, 2+d[i+1][k-1]);
                } else {
                    int k=i+1;
                    while (k<j && a[k]!='1') ++k;
                    if (k<j) z=max(z, 2+d[k+1][j-1]);
                }
            }
            d[i][j]=z;
            if (j==i+n-1) best=max(best,z);
        }
    }
    return best;
}

int main() {
    for (int m=1; m<=13; ++m) {
        string s=string(m,'0')+string(m,'1'), witness;
        int minimum=m+1, checked=0;
        do {
            if(s[0]!='0' || s.back()!='1') continue;
            const string circle=s+s;
            bool first=true;
            for (int i=1; i<2*m; ++i)
                if(circle.compare(i,2*m,s)<0) {first=false; break;}
            if(!first)continue;
            ++checked;
            int value=capacity(s);
            if(value<minimum) {minimum=value; witness=s;}
        } while (next_permutation(s.begin(),s.end()));
        cout<<m<<" "<<checked<<" "<<minimum<<" "<<witness<<endl;
        assert(minimum == (m<8 ? m : m-1));
    }
}
