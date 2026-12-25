// Filter marks on a balanced circle by two alternating groupings in safe halves.
#include <iostream>
#include <cassert>
#include <algorithm>
using namespace std;
constexpr int m=10, n=2*m;
int w[2*n], d[2*n];
long long total, fail;
bool covers(){
  for (int i=0;i<m;++i){
    if (d[(i+n-1)%n] || d[i+m-1]) continue;
    int sum=0;
    for(int j=0;j<m;++j) sum+=w[i+j];
    if(sum*2!=m) return true;
    for(int p=0;p<=1;++p){
      int a[20],b[20],q=0,r=0;
      for(int j=0;j<m;++j){
        if (w[i+j]==p) a[q++]=i+j;
        if (w[i+n-1-j]!=p) b[r++]=i+n-1-j;
      }
      assert(q==r && q%2==1);
      for(int offset=0;offset<=1;++offset){
        int gain=0;
        for(int j=0;j<q-1;++j){
          int u=d[a[j]], v=d[b[j]-1], x=d[a[j+1]-1], y=d[b[j+1]];
          gain+=(j%2==offset ? max(x+v,u+y) : u*v+x*y);
        }
        if(gain>=2)return true;
      }
    }
  }
  return false;
}
void search(int i,int left,int ones){
  if (left<0 || ones<left || n-i-ones<left) return;
  if(i==n){
    ++total;
    if(!covers()){
      ++fail;
      for(int j=0;j<n;++j)cout<<w[j];
      cout<<" ";
      for(int j=0;j<n;++j)cout<<d[j];
      cout<<"\n";
    }
    return;
  }
  for(int a=0;a<=1;++a){
    w[i]=w[i+n]=a;
    d[i]=d[i+n]=0;
    search(i+1,left,ones-a);
    if(left>0 && i+1<n){
      w[i+1]=w[i+1+n]=1-a;
      d[i+1]=d[i+1+n]=0;
      d[i]=d[i+n]=1;
      search(i+2,left-1,ones-1);
    }
  }
}
int main(){
  w[0]=w[n]=0; w[1]=w[n+1]=1;
  d[0]=d[n]=1; d[1]=d[n+1]=0;
  for(int t=5;t<=6;++t){
    total=fail=0;
    search(2,t-1,m-1);
    assert(total==(t==5 ? 4036032 : 2882880));
    assert(fail==0);
    cout<<m<<" "<<t<<" "<<total<<" "<<fail<<"\n";
  }
}
