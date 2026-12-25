// Independent replay. A record indexes suffix lengths in a shared buffer.
// Use all masks without comparing their free bits. Enumerate complete
// assignments to the next one or two X sites by depth-first search.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;

constexpr int dead = -100;
using State = array<int8_t, 40>;
// Last d, penultimate and last y gaps, flag, then [pending X][pending Y][mask].
int slot(int i,int j,int f) { return 4+18*i+6*j+f; }

bool verify(const State& s,int target,int pending=1) {
    for(int j=0;j<=pending;j++) for(int f=0;f<5;f++)
        if(s[slot(0,j,f)]>=target) return true;
    return false;
}

struct Search {
    bool inside, paired=false, flank=false, clusters=false;
    State out;
    int xc[2],yc[4];

    static int norm(int v) { return v<=3 ? v : 2+v%2; }

    void walk(int i,int j,int f,int val) {
        if(i<=1 && j<=(flank ? 2 : i+1) && val >= -2-4*i) {
            int k=slot(i,j,f);
            out[k]=max(int(out[k]),norm(val));
        }
        if(!i || !j) return;
        int d=xc[i-1], e=yc[j-1];
        for(int k=1;k<=2 && k<=j;k++) {
            if(k==2) e+=yc[j-2];
            int r=0;
            for(int b=k;b<=min(3,j);b++) {
                if(b>k) r+=yc[j-b];
                auto use=[&](int m,int gain) {walk(i-1,j-b,m,val+2*gain);};
                int finish = r==2 ? 2 : 0;
                if(f==5) {
                    if(!r) use(3,1);
                    else {use(4,2);use(finish,2);}
                } else if(d&1) {
                    if(!r) {
                        if(f==3) use(0,3);
                        if(f!=4 || e>3) use(3,1);
                    } else {
                        if(f==4 || d>3) use(finish,2);
                        if(f!=4 || e>3) use(4,2);
                    }
                } else if(f==4) {
                    if(d==2) {
                        if(!r && e==2) use(4,2);
                    } else if(r) {
                        if(d>4 || e==2 || r==2) use(4,2);
                    } else {
                        use(d==4 && e>2 ? 1 : 3,1);
                    }
                } else if(!r) {
                    int freeX=(f&1) || d==2 || e>2;
                    int freeY=(f&2) || e==2 || d>2;
                    use(freeX + 2*freeY,1);
                    if(f==3 || (f==2 && d==2)) use(e==2 ? 2 : 0,2);
                    if(f==3 || (f==1 && e==2)) use(d==2,2);
                    if(!paired && d==6 && (f&1) && e>2) use(3,2);
                    if(inside && d==6 && !(f&1) && e>2) use(2,2);
                    if(inside && e>=16 && d>=4) use(f&2 ? 3 : 1,2);
                } else {
                    if(inside && e>=16 && d>=4 && f>=2) use(4,3);
                    if(flank && d==6 && (f&1) && (e==2 || f==3)) use(finish,3);
                    if(inside && d==6 && e>2 && (f&1)) use(4,3);
                    if(d>2 && (e==2 || d==6 || f>=2)) use(finish,2);
                    if(d==2 ? (e==2 || r==2 || f>=2) : e>2) use(4,2);
                }
            }
        }
    }

    State next(const State& s,int d,char letter,bool spare) {
        out.fill(dead);
        bool opening = !s[0] && !s[3];
        bool turn = s[0] && d%2;
        bool skip = !d;
        bool force=flank ? ((s[3]&1) && (!clusters || letter=='L')) : (s[0]==2 && !paired);
        int y=(opening || turn) ? (force ? 5 : 3) : (letter=='T' ? 2 : 4);
        if(letter=='l' || letter=='s') y=16;
        int pair=letter=='s' || letter=='T' || letter=='S';
        int price=skip ? 1 : pair ? 4 : 3;
        out[0]=skip ? s[0] : d;
        out[1]=pair ? y : turn ? 0 : s[2];
        out[2]=pair ? 2 : y;
        out[3]=spare ? (skip ? 1 : letter=='L' ? 3-s[3] : s[3]) : (s[3] || turn);
        if(inside) out[3]=s[3] || y==16 || (d==6 && y>2);
        if(paired) out[3]=d==2 || (d==4 && s[3]);
        if(flank) out[3]=(s[0]==3 && d==2) + 2*(turn || s[3]>=2);
        xc[0]=skip ? s[0] : d;
        xc[1]=s[0];
        yc[0]=out[2];
        yc[1]=out[1];
        yc[pair+1]=s[2];
        yc[pair+2]=s[1];
        for(int i=0;i<=1;i++) for(int j=0;j<=(flank ? 2 : i+1);j++) for(int f=0;f<6;f++){
            int v=s[slot(i,j,f)];
            if(v==dead || (turn && i)) continue;
            int a=i+!skip, b=1+pair+(turn ? 0 : j);
            if(skip) {
                if(b<=a+1 && v-price>=-2-4*a)
                    out[slot(a,b,f)]=v-price;
            } else walk(a,b,f,v-price);
        }
        return out;
    }
};

void audit(bool spare,bool inside=false) {
    State start;
    start.fill(dead);
    fill_n(start.begin(),4,0);
    start[slot(0,0,5)]=0;
    set<State> seen={start};
    vector<State> stack={start};
    int64_t edges=0, tests=0;
    while(!stack.empty()){
        State s=stack.back(); stack.pop_back();
        for(int d : {0,2,3,4,5,6}) {
            if(!d) {
                if(!spare || s[3]) continue;
            } else if(!s[0]) {
                if(d!=5) continue;
            } else {
                if((spare || inside) && d%2) continue;
                if(d==2 && s[0]<5) continue;
                if(d==4 && s[0]==2) continue;
            }
            for(char c : {'*','L','S','T','l','s'}){
                if((c=='l'||c=='s') && (!inside || !s[0])) continue;
                if((c=='*')!=(d==0)) continue;
                if(c=='L' && spare && !s[3]) continue;
                if(c=='T' && d%2 && !(spare && !s[0] && s[3])) continue;
                Search q;
                q.inside=inside;
                State r=q.next(s,d,c,spare);
                edges++;
                if(!spare || r[3]==2) {
                    tests++;
                    assert(verify(r,r[3] ? 0 : -1));
                }
                if(seen.insert(r).second) stack.push_back(r);
            }
        }
    }
    cout<<"inside "<<inside<<" spare "<<spare<<" states "<<seen.size()<<" edges "<<edges<<" tests "<<tests<<endl;
}
// S64 uses only S/T. A gap of six carries no promised hook.
// The flag records a short X gap since the last switch or long gap.
void audit_paired() {
    State start;
    start.fill(dead);
    fill_n(start.begin(),4,0);
    start[slot(0,0,5)]=0;
    set<State> seen={start};
    vector<State> stack={start};
    int edges=0;
    while(!stack.empty()){
        State s=stack.back(); stack.pop_back();
        for(int d : {2,3,4,6}){
            if((!s[0] && d!=3) || (s[3] && d==2)) continue;
            for(char c : {'S','T'}){
                if(c=='T' && d==3) continue;
                Search q;
                q.inside=false;
                q.paired=true;
                State r=q.next(s,d,c,false);
                edges++;
                assert(verify(r,0));
                if(seen.insert(r).second) stack.push_back(r);
            }
        }
    }
    cout<<"paired states "<<seen.size()<<" edges "<<edges<<endl;
}
// S65. The low flag bit forces a long exit. The high bit means
// at least two blocks. Even a pending double may be left at a turn.
void audit_flank(bool clusters) {
    State start;
    start.fill(dead);
    fill_n(start.begin(),4,0);
    start[slot(0,0,5)]=0;
    set<State> seen={start};
    vector<State> stack={start};
    int edges=0, raised=0;
    while(!stack.empty()){
        State s=stack.back(); stack.pop_back();
        for(int d : {2,3,4,5,6}){
            if(!s[0] && d!=5) continue;
            if(d==2 && !(s[0]&1) && s[0]!=6) continue;
            if(d==4 && s[0]==2) continue;
            for(char c : {'L','S','T'}){
                if(c=='T' && d%2) continue;
                Search q;
                q.inside=false;
                q.flank=true;
                q.clusters=clusters;
                State r=q.next(s,d,c,false);
                edges++;
                raised+=r[3]>=2;
                assert(verify(r,r[3]>=2 ? 0 : -1,2));
                if(seen.insert(r).second) stack.push_back(r);
            }
        }
    }
    cout<<"clusters "<<clusters<<" one flank states "<<seen.size()<<" edges "<<edges<<" upper "<<raised<<endl;
}
int main(){audit_flank(true);audit_flank(false);audit_paired();audit(false);audit(true);audit(false,true);}
