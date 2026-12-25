// S135. First generator for the three rows in GAPS.md.
// A counts chosen centers, B counts opposite doubles in alternating runs.
// A common subsequence with the reversed complement of length 32
// certifies 16 nested pairs. Failure to find one only emits a candidate.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
using namespace std;
using U=uint64_t;
int X,Y,r;
int A[32],B[32];

long long tested=0, leaves=0,yg=0;
constexpr int h=16;

// Bits of state are the positions where the LCS prefix length increases.
inline bool cut(U w,U op,U mask,int n){
  U state=0;
  for(int i=0;i<n;i++){
    U available=state|((w&1)?mask^op:op);
    state=available&~(available-((state<<1)|1));
    w>>=1;
  }
  return __builtin_popcountll(state)>=2*h;
}

// Try all run boundaries in both directions of the two colors.
bool ok(int x){
 ++tested;
 int n=x+Y;
 U w=0,op=0,mask=(U(1)<<n)-1;
 int pos=0;
 for(int i=0;i<r;++i){
    pos+=B[i];
    w|=((U(1)<<A[i])-1)<<pos;
    pos+=A[i];
    op|=((U(1)<<A[i])-1)<<(n-pos);
 }
 for(int i=0;i<r;++i){
    if(cut(w,op,mask,n))return true;
    int k=B[i];
    w=(w>>k)|((w<<(n-k))&mask);
    op=(op>>(n-k))|((op<<k)&mask);
    if(cut(w,op,mask,n))return true;
    k=A[i];
    w=(w>>k)|((w<<(n-k))&mask);
    op=(op>>(n-k))|((op<<k)&mask);
 }
 return false;
}

// Parent of a positive composition removes a token at its leftmost
// maximum. To invert this, increment a maximum, or an earlier position
// one shorter than the maximum. Pruning uses only deletion monotonicity.
void up(int x, int first,int mx){
 if(x>=21 && ok(x))return;
 if(x==X){
   ++leaves;
   for(int i=0;i<r;i++)cout<<string(B[i],'Y')<<string(A[i],'X');
   cout<<'\n';
   return;
 }
 for(int i=0;i<r;i++){
    if(A[i]==mx || (i<first && A[i]==mx-1)){
        A[i]++;up(x+1,i,A[i]);A[i]--;
    }
 }
}

// One maximal Y composition up to rotation and reflection.
void ycomp(int j,int left){
 if(j==r){
   if(left)return;
   int best=0,second=0,third=0;
   for(int i=0;i<r;++i){
      int t=B[i];
      if(t>best)swap(t,best);
      if(t>second)swap(t,second);
      third=max(third,t);
      if(B[i]>B[0])return;
      for(int sign:{1,-1}) for(int k=0;k<r;k++){
        int a=B[k],b=B[(i+sign*k+r)%r];
        if(a>b)break;
        if(a<b)return;
      }
   }
   if(Y==21 && r>8 && best+second<10 && best+second+third<12)return;
   if(Y==20 && r>8 && best+second<9)return;
   if(Y==19 && best+second<10)return;
   yg++;
   fill(A,A+r,1);
   up(r,0,1);
   return;
 }
 int limit=min(j?B[0]:Y,left-(r-j-1));
 for(int v=j?1:(left+r-1)/r;v<=limit;++v){
   B[j]=v;ycomp(j+1,left-v);
 }
}
int main(int argc,char**argv){
 assert(argc==5);
 X=atoi(argv[1]);Y=atoi(argv[2]);
 assert(Y>=19 && Y<=21 && X==64-2*Y);
 assert(1<=atoi(argv[3]) && atoi(argv[3])<=atoi(argv[4]) && atoi(argv[4])<=13);
 for(r=atoi(argv[3]);r<=atoi(argv[4]);r++){
   leaves=yg=tested=0;
   ycomp(0,Y);
   cout.flush();
   cerr<<X<<" "<<Y<<" r "<<r<<" checked "<<yg<<" "<<tested<<" leaves "<<leaves<<endl;
 }
}
