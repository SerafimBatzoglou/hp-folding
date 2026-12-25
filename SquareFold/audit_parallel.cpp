// S72 parallel two-step advances. A record indexes suffix lengths in a shared buffer.
// Use all masks without comparing their free bits. Enumerate complete
// assignments to the next one or two X sites by depth-first search.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>

#include <vector>
using namespace std;


constexpr int dead = -100;
using State = array<int8_t, 41>;
// Last X gap, previous two Y gaps, [pending X][pending Y][mask], S68 credit, outstanding short advance.
int slot(int i,int j,int f) { return 3+18*i+6*j+f; }

bool verify(const State& s,int target) {
    for(int j=0;j<=2;j++) for(int f=0;f<5;f++)
        if(s[slot(0,j,f)]>=target) return true;
    return false;
}

struct Search {

    State out;
    int xc[2],yc[4];

    static int norm(int v) { return v<=3 ? v : 2+v%2; }

    void walk(int i,int j,int f,int val) {
        if(i<=1 && j<=2 && val >= -4-4*i) {
            int k=slot(i,j,f);
            out[k]=max(int(out[k]),norm(val));
        }
        if(!i || !j) return;
        int d=xc[i-1], e=yc[j-1];
        for(int k=1;k<=j;k++) {
            if(k>=2) e+=yc[j-k];
            int r=0;
            for(int b=k;b<=j;b++) {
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
                        if(f&1) use(r==2 ? 3 : 1,2);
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
                    if(d==6 && (f&1) && e>2) use(3,2);
                } else {
                    if(d==6 && (f==3 || (f==1 && e==2))) use(finish,3);
                    if(d>2 && (e==2 || d==6 || f>=2)) use(finish,2);
                    if(d==2 ? (e==2 || r==2 || f>=2) : e>2) use(4,2);
                }
            }
        }
    }

    State next(const State& s,int d,char letter) {
        out.fill(dead);
        bool turn = s[0] && d%2;
        int y=d%2 ? 3 : ((letter=='T' || letter=='Z') ? 2 : 4);
        int pair=letter!='L' && letter!='Z';
        out[0]=d;
        out[40]=letter=='Z' ? s[40] : int(d==2);
        out[1]=pair ? y : turn ? 0 : s[2];
        out[2]=pair ? 2 : y;
        xc[1]=s[0];
        yc[0]=out[2];
        yc[1]=out[1];
        yc[pair+1]=s[2];
        yc[pair+2]=s[1];
        for(int i=0;i<=1;i++) for(int j=0;j<=2;j++) for(int f=0;f<6;f++){
            int v=s[slot(i,j,f)];
            if(v==dead || (turn && i)) continue;
            // If X remains pending, storing just d=3 is conservative.
            xc[0]=(turn && j) ? 5 : d;
            int refund = s[40] && letter!='Z' && (d==2 || d==4);
            walk(i+1,1+pair+(turn ? 0 : j),f,v-3-pair+refund);
        }
        if (d==2 && letter!='T' && letter!='Z' && s[39]!=dead){
            int j=letter=='S', p=slot(0,j,3);
            out[p]=max(int(out[p]),int(s[39])-j);
        }
        if (turn && letter=='L')
            out[39]=max(s[slot(0,1,3)],s[slot(0,2,3)]);
        return out;
    }
};


int main() {
    State start;
    start.fill(dead);
    fill_n(start.begin(),3,0);
    start[slot(0,0,5)]=0;
    map<State,int> seen={{start,0}};
    vector<State> todo={start};
    int64_t edges=0;
    for(size_t it=0; it<todo.size(); ++it) {
        State s=todo[it];
        for(int d : {2,3,4,6}) {
            if(!s[0] && d!=3) continue;
            for(char c : {'L','S','T','Z'}){
                if(c=='Z' && d!=2) continue;
                if(c=='T' && d==3) continue;
                Search q;
                State r=q.next(s,d,c);
                edges++;
                assert(verify(r,-1));
                if(seen.emplace(r,todo.size()).second) todo.push_back(r);
            }
        }
    }
    cout<<"states "<<seen.size()<<" edges "<<edges<<endl;
}
