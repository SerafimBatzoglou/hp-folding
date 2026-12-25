// Candidate producer only. Compile with Clang C++17, assertions enabled.
// Each record contains 18 little-endian 64-bit words. Decoding and all
// decisions about the interval are rechecked in Lean.
#define SQUARE_FOLD_PATHS_ONLY
#include "paths.cpp"
#include "lane_tracer.h"
#include <cstdio>
#include <cstdlib>
#include <vector>

namespace {
using U=std::uint64_t;
using W=unsigned __int128;
using B=std::uint8_t;
int m,N,beginAfter;
long long calls=0,steps=0,orders=0,rotations=0,residuals=0,paths=0;
long long lengths[1024]{};
bool quick=false;
U minKey=0,maxKey=0;
struct Record {
    U suffix;
    B k,h,a,b,j,r,l,i;
    B d,e,z,zero,pivot,second,pad1,pad2;
    U data[15];
    void write()const {
        static_assert(sizeof(Record)==18*8);
        if(std::fwrite(this,sizeof(Record),1,stdout)!=1)std::abort();
    }
    void printPath(int index) {
        if(quick){
            auto root=gate::tracer.fill(n,target,color,unit);
            if(!gate::tracer.trace(root,target,data+5*index))std::abort();
            ++paths;
            return;
        }
        auto text=path();
        assert(!text.empty());
        int x=std::stoi(text.substr(std::strlen("(.leaf ⟨")));
        int y=std::stoi(text.substr(text.find(',')+1));
        if(y<x)y+=n;
        int count=0,f=1;
        W u=0,v=0;
        U w=0;
        for(;;){
            u|=W(1)<<x;
            v|=W(1)<<y;
            auto q=table[x][y].trace[f];
            if(q.mode==stop)break;
            if(q.mode==swapArms || q.mode==slide)w|=U(1)<<count;
            ++count;
            x=q.x;y=q.y;f=q.tail;
        }
        assert(count<=target);
        v|=(W(1)<<(target-count))-1;
        auto p=data+index*5;
        p[0]=w;p[1]=U(u);p[2]=U(u>>64);p[3]=U(v);p[4]=U(v>>64);
        ++paths;
    }
    void certify() {
        ++steps;
        int head=zero?1+j:1,shift=zero?1+j+z:1+l,len=zero?i:z;
        int width=zero?1+j+z+i:1+l+z+r;
        U bits=((U(1)<<head)-1)|(((U(1)<<len)-1)<<shift)|(suffix<<width);
        n=N-k+width;
        for(int p=0;p<n;p++)color[p]=color[p+n]=(bits>>p)&1;
        for(int p=0;p<n;p++)unit[p]=color[p]==color[p+1]?0:-1;
        auto [s,t]=gate::table.find(n,target,color);
        assert(s!=-1);
        if(s==-2)printPath(0);
        else {
            assert(s!=t && unit[s]<0 && unit[t]<0);
            pivot=s+1;second=t+1;
            unit[s]=0;printPath(0);
            unit[s]=unit[t]=1;printPath(1);
            unit[t]=0;printPath(2);
        }
        write();
    }
};

// A state denotes the suborder 1^v 0^(a+1-u).
struct State { int u,v; };
struct Search {
    U x;
    int k,a,b;
    State prev[32][32];
    bool test(U prefix,int width) const {
        U bits=prefix|(x<<width);
        int size=N-k+width;
        static U memory[1<<20];
        U signature = bits | (U(1)<<size);
        U &slot=memory[(signature*0x9e3779b97f4a7c15ULL)>>44];
        if(quick&&(slot>>1)==signature)return slot&1;
        ++calls;
        for(int p=0;p<size;p++)color[p]=(bits>>p)&1;
        bool pass=gate::table.find(size,target,color).j!=-1;
        if(quick)slot=(signature<<1)|pass;
        return pass;
    }
    bool zyz(int l,int j,int r) const {
        return test(1|(((U(1)<<j)-1)<<(l+1)),l+j+r+1);
    }
    bool yzy(int j,int l,int i) const {
        return test((U(1)<<(1+j))-1|(((U(1)<<i)-1)<<(1+j+l)),j+l+i+1);
    }
    void edge(State p,State q) const {
        Record s{};
        s.k=k;s.suffix=x;s.a=a;s.b=b;
        s.j=p.v;s.r=a+1-p.u;
        if(q.u){
            s.l=q.u;s.i=b+1-q.v;
            s.d=q.v;s.e=a+1-q.u;
        }else if(s.r)s.l=a;
        else s.i=b;
        s.zero=s.l+s.r>a;
        int z=s.zero ? s.l+s.r-a : s.i+s.j-b;
        assert(z>0 && z<=31);
        s.z=z;
        s.certify();
    }
    bool done(State v) const {
        State chain[1024];int size=0;
        while(true){
            assert(size<1024);
            chain[size++]=v;
            if(!v.v||v.u>a)break;
            v=prev[v.u][v.v];
        }
        ++orders;++lengths[size];
        for(int i=size-1;i>=0;i--)edge(chain[i],i?chain[i-1]:State{});
        return true;
    }
    bool run() {
        if(a && zyz(a,0,0))return done({1,0});
        if(b && yzy(b,0,0))return done({a+1,b});
        if(!a||!b)return false;
        int i=(a+1)/2,j=b/2+1;
        if(zyz(i,j,0)&&yzy(b+1-j,a+1-i,0)){
            prev[i][b+1-j]={1,0};return done({i,b+1-j});
        }
        State now[32]={{1,0}};
        int cur=1,y[32]{};
        int blocked[32]{};
        while(cur>0){
            bool changed[32]{};
            for(int ix=0;ix<cur;ix++){
                int u=now[ix].u,v=now[ix].v;
                auto expand=[&](int l,int j){
                    prev[l][j]={u,v};changed[l]=true;
                    for(int p=l;p<=a && y[p]<j;p++)y[p]=j;
                    if(quick&&j<=blocked[l])return false;
                    if(yzy(j,a+1-l,0))return true;
                    if(quick)for(int p=l;p<=a&&blocked[p]<j;p++)blocked[p]=j;
                    return false;
                };
                // Use the rightmost feasible state at each height.
                int limit=v;
                for(int s=1;s<u;s++){
                    int l=quick?u-s:s;
                    int q=y[l]+1;
                    if(q>limit)continue;
                    if(!zyz(l,v-q+1,a+1-u)){
                        if(quick)limit=q-1;
                        continue;
                    }
                    int lo=q,hi=limit+1;
                    while(lo+1<hi){
                        int mid=(lo+hi)/2;
                        if(zyz(l,v-mid+1,a+1-u))lo=mid;else hi=mid;
                    }
                    if(expand(l,lo))return done({l,lo});
                    if(quick)limit=lo;
                }
                limit=b;
                for(int l=a;l>=u;--l){
                    int q=y[l]+1;
                    if(q>limit)continue;
                    if(!yzy(v,l-u+1,b+1-q)){
                        if(quick)limit=q-1;
                        continue;
                    }
                    int lo=q,hi=limit+1;
                    while(lo+1<hi){
                        int mid=(lo+hi)/2;
                        if(yzy(v,l-u+1,b+1-mid))lo=mid;else hi=mid;
                    }
                    if(expand(l,lo))return done({l,lo});
                    if(quick)limit=lo;
                }
            }
            cur=0;
            for(int l=1;l<=a;l++)if(changed[l]&&y[l]>y[l-1])now[cur++]={l,y[l]};
        }
        return false;
    }
};

static Search search;
void visit(int k,U base,int r){
    if(base>=maxKey||base+(U(1)<<k)<=minKey)return;
    if(k==N-10){
        std::fflush(stdout);
        std::fprintf(stderr,"prefix %llu calls %lld steps %lld paths %lld residual %lld\n",
            (unsigned long long)(base>>k),calls,steps,paths,residuals);
    }
    U mask=(U(1)<<N)-1,hi=base+(U(1)<<k)-1,inv=mask-base;
    Record raw{};
    raw.k=k;raw.suffix=base>>k;
    for(int p=1;p<N;p++){
        if(((hi>>p)|(hi<<(N-p)&mask))<base || ((inv>>p)|(inv<<(N-p)&mask))<base){
            ++rotations;raw.h=N-p;raw.write();return;
        }
    }
    int a=k-r,b=r-1;
    if(!a||!b||N-k>=beginAfter){
        search.k=k;search.a=a;search.b=b;search.x=raw.suffix;
        if(search.run())return;
        if(!a||!b){
            ++residuals;raw.h=127;raw.write();return;
        }
    }
    visit(k-1,base,r);
    visit(k-1,base+(U(1)<<(k-1)),r-1);
}
}
int main(int argc,char**argv){
    if(argc>1 && std::string(argv[1])=="--quick"){quick=true;++argv;--argc;}
    if(argc!=4 && argc!=6)return 2;
    m=std::atoi(argv[1]);target=std::atoi(argv[2]);beginAfter=std::atoi(argv[3]);
    if(m<7||m>28||target<4||target>m||beginAfter<4)return 2;
    N=2*m;
    maxKey=U(1)<<N;
    if(argc==6){
        minKey=std::strtoull(argv[4],nullptr,10);
        maxKey=std::strtoull(argv[5],nullptr,10);
    }
    visit(N,0,m);
    if(std::fflush(stdout))return 1;
    std::fprintf(stderr,"m %d t %d orders %lld rotations %lld calls %lld steps %lld paths %lld residual %lld\n",
        m,target,orders,rotations,calls,steps,paths,residuals);
    for(int w=1;w<1024;w++)if(lengths[w])std::fprintf(stderr,"length %d count %lld\n",w,lengths[w]);
}
