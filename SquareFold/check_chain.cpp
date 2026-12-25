// A finite parity-only lower bound. 0 and 1 denote the two index parities.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <string>
using namespace std;

constexpr int lim=18;
int d[4][4*lim][4*lim];
int full(string w){
    const int n=w.size();
    w+=w;
    int best=0;
    for(int i=2*n-1;i>=0;--i){
        for(int j=i+1;j<2*n && j<i+n;++j){
            int a=w[i]-'0';
            for(int s=0;s<4;s++){
                int z=max(d[s][i+1][j],d[s][i][j-1]);
                if(w[i]!=w[j]){
                    // Low bit of s is previous left color. High bit means
                    // its current group still has just one rung.
                    int nxt=a==s%2?a:a+2;
                    z=max(z,1+(s==a+2)+d[nxt][i+1][j-1]);
                }
                d[s][i][j]=z;
                if(j-i==n-1 && s<2)best=max(best,z);
            }
        }
    }
    return best;
}

// Enumerate nested rung transitions explicitly on the remaining hard cases.
int stronger(string w){
    const int n=w.size();
    w+=w;
    int best=0;
    int opt[2][4*lim][4*lim]={};
    for(int i=2*n-1;i>=0;--i){
        for(int j=i+1;j<2*n && j<i+n;++j){
            if(w[i]==w[j])continue;
            int a=1,b=1;
            bool left=false;
            for(int x=i+1;x<j-1;++x){
                bool right=false;
                for(int y=j-1;y>x;--y){
                    if(w[x]!=w[y]){
                        const int q=1+opt[0][x][y],g=1+opt[1][x][y];
                        int extra=int(left)+int(right)+int(left&&right);
                        if(w[x]!=w[i]){
                            // Switch with or without a contact on the same arm.
                            a=max(a,g);
                            b=max({b,g,q+2});
                        } else {
                            // Even gaps, possibly with both lengths >=4.
                            a=max(a,q);
                            b=max({b,g,q+1});
                            if(x-i>=2 && j-y>=2){
                                a=max(a,g);
                                b=max(b,g+extra);
                            }
                        }
                    }
                    right|=w[y]!=w[j];
                }
                left|=w[x]!=w[i];
            }
            opt[0][i][j]=a;
            opt[1][i][j]=b;
            best=max(best,b);
        }
    }
    return best;
}

int m,r,A[lim],B[lim],goal;
long long count0,hard,last;
string worst;

// The ordinary reflection gives a cheap lower bound on full().
void test(){
    ++count0;
    for(int t=0;t<r;t++){
        int z=0;
        for(int i=0;i<r;i++){
            int v=min(A[i],B[(t-i+r)%r]);
            z+=v+(v>=2);
        }
        if(z>=goal && 8*z>=6*m+6)return;
    }
    ++hard;
    string s;
    for(int i=0;i<r;i++){
        s.append(A[i],'0');
        s.append(B[i],'1');
    }
    int v=full(s);
    if(v<goal) {goal=v;worst=s;}
    if(8*v<6*m+6 && m>=3){
        ++last;
        if(8*stronger(s)<6*m+6){cerr<<"failed "<<s<<endl;exit(1);}
    }
}

void rightPart(int k,int rem){
    if(k==r-1){B[k]=rem;test();return;}
    for(int z=1;z<=rem-(r-1-k);z++){
        B[k]=z;
        rightPart(k+1,rem-z);
    }
}

void leftPart(int k,int rem){
    if(k==r-1){
        A[k]=rem;
        for(int j=1;j<r;j++)
            for(int i=0;i<r;i++){
                if(A[(i+j)%r]>A[i])return;
                if(A[(i+j)%r]<A[i])break;
            }
        rightPart(0,m);
        return;
    }
    for(int z=1;z<=rem-(r-1-k);z++){
        A[k]=z;
        leftPart(k+1,rem-z);
    }
}

int main(){
    for(m=1;m<=lim;m++){
        count0=hard=last=0;
        goal=2*m+1;
        for(r=1;r<=m;r++)leftPart(0,m);
        cout<<m<<" "<<count0<<" "<<hard<<" "<<last<<" "<<goal<<" "<<worst<<endl;

    }
}
