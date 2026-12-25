// S118. Reverse replay by counts of doubles. All ceilings tested by products.
#include <algorithm>
#include <cassert>
#include <iostream>
using namespace std;

bool possible(int r,int m,int surplus,int u) {
    int limit=(3*(2*m+1+surplus)-1)/8;
    // h is an upper limit for half-weight on failure.
    int h=2*limit+1;
    auto above=[r](int a,int b,int z) {
        if (a<b) swap(a,b);
        // Return true if matching more than z pairs is forced.
        if (r==4) return 60*z<min(15*a+27*b,49*b);
        return 26*z<min(6*a+12*b,21*b);
    };
    bool reachable[2][80][80]={};
    for (int j=0; j<=u; ++j) {
        int X=m-u+j, Y=m+surplus-j;
        int k=j%2;
        bool any=false;
        for (int s=0; s<=X/2; ++s) for (int t=0; t<=Y/2; ++t) {
            bool& active=reachable[k][s][t];
            active=false;
            if (j) {
                // The preceding state has one fewer X and one more Y.
                auto& prev=reachable[1-k];
                if (!((2*s<X && (prev[s][t] || (2*t<=Y-1 && prev[s][t+1]))) ||
                      (s && (prev[s-1][t] || (2*t<=Y-1 && prev[s-1][t+1]))))) continue;
            }
            if (above(3*X-2*s,3*Y-2*t,h)) continue;
            int a=X-2*s, b=Y-2*t;
            // Four linear lower bounds for the doubled payment, with a
            // further bound for forced double-double pairs.
            int z=min({h/3,(h+min(a,b))/4,(h+a+b)/5,(h+2*a+2*b)/6});
            if (above(X-s,Y-t,z)) continue;
            active=true;
            any=true;
        }
        if (!any) return false;
    }
    return true;
}

int main() {
    for (int r : {4,5}) for (int u=0; u<=2*r; ++u) {
        cout<<r<<" "<<u;
        for (int e=0; e<=1; ++e) {
            int last=25;
            for (int m=26; m<=(r==4?84:150); ++m)
                if (possible(r,m,e,u)) last=m;
            cout<<" "<<last;
        }
        cout<<"\n";
    }
}
