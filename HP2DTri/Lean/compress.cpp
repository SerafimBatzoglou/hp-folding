// Export sufficient geometric representatives for the class graph.
// No successful check in this generator is trusted by Lean. From Lean/,
// c++ -std=c++20 -O3 compress.cpp -o ../.scratch/compress
// ../.scratch/compress > ../.scratch/blocks
#include "../mobile.hpp"
#include <tuple>
using namespace mobile;
struct Block{vector<int> ids; State s;int cls;};
Block make(const Graph&g,vector<int> a){
 auto s=g.states[a.front()];int i=g.cls[a.front()];
 for(int j:a){
  assert(i==g.cls[j]&&s.right==g.states[j].right);
  s.hs&=g.states[j].hs; s.used|=g.states[j].used;
 }
 return {std::move(a),s,i};
}
// An occupancy label uses three five-row columns, starting at right-2.
Mask occ(State s) { return ((s.used >> (5*(s.right+2)))<<2) | s.right; }

// Six columns of five exact sites, with three zero bits between columns.
Mask hmask(State s){
 Mask a=0;
 for(int x=-3;x<=2;++x)for(int y=-2;y<=2;++y)
    if(s.hs&bit({x,y}))a |= Mask(1)<<(8*(x+3)+y+2);
 return a;
}
int xy(Point p){
 assert(abs(p.x)<=3 && abs(p.y)<=3);
 return (p.x+3)*8+p.y+3;
}

int main(){
 Graph g;
 vector<Block> blocks;
 map<pair<int,int>,vector<int>> parts;
 for(int i=0;i<int(g.states.size());i++)parts[{g.cls[i],g.states[i].right}].push_back(i);
 for(auto&[p,v]:parts)blocks.push_back(make(g,v));
 auto check=[&](State s, Action a,State t,int k,int v){
   if(a.lo<s.right-2|| (a.occupied&s.used))return 1;
   if(popcount(s.hs&a.near)<v+(k==0))return 2;
   if(s.right>t.right+a.q.x || t.right+a.q.x<a.hi)return 3;
   auto nxt=g.update(s,a,t.right+a.q.x);
   if(t.hs&~nxt.hs)return 4;
   if(nxt.used&~t.used)return 5;
   return 0;
 };
 for(int iteration=0;;++iteration){
  vector<Block> todo;
  vector<vector<int>> target(g.edges.size());
  vector<int> pos(g.states.size());
  for(int i=0;i<int(blocks.size());i++){
   target[blocks[i].cls].push_back(i);
   for(int z:blocks[i].ids)pos[z]=i;
  }
  int splits=0,total=0;
  // Entry t is the concrete choice for the t-th block of its class.
  vector<array<int,8>> witnesses;
  for(auto &blk:blocks){
   auto s=blk.s;
   if(blk.cls==g.cls[0]){
    assert((s.hs&~bit(O))==0);
   }
   if(g.final[blk.cls])assert(s.terminal());
   for(int k=0;k<3;++k)for(auto e:g.edges[blk.cls][k]){
    total++;
    bool ok=false;
    for(int u:target[e.to]){
     auto t=blocks[u].s;
     for(auto a:g.moves[k])if(!check(s,a,t,k,e.value)){
      witnesses.push_back({pos[blk.ids.front()], k, u, e.value,
          xy(a.q), xy(a.a), xy(a.b), (a.sign==1)});
      ok=true;
      break;
     }
     if(ok)break;
    }
    if(ok)continue;
    map<tuple<int,int,Mask>,vector<int>> groups;
    for(int z:blk.ids){
      bool valid=false;
      for(auto x:g.physical[z][k])if(x.value==e.value&&g.cls[x.to]==e.to){
        groups[{pos[x.to],x.action,g.states[z].hs&g.moves[k][x.action].near}].push_back(z);
        valid=true;
        break;
      }
      assert(valid);
    }
    if(groups.size()<2){cerr<<"error "<<blk.cls<<" "<<k<<" "<<e.to<<" "<<e.value<<endl;abort();}
    for(auto& [group,v]:groups)todo.push_back(make(g,v));
    ++splits;
    goto next;
   }
   todo.push_back(blk);
   next:;
  }
  cerr<<iteration<<" blocks "<<blocks.size()<<" edges "<<total<<" split "<<splits<<endl;
  if(!splits){
    cout<<g.edges.size()<<" "<<blocks.size()<<" "<<pos[0]<<" "<<witnesses.size()<<"\n";
    for(auto& b:blocks)
       cout<<b.cls<<" "<<g.final[b.cls]<<" "<<occ(b.s)<<" "<<hmask(b.s)<<"\n";
    for(auto& row:witnesses){
       for(auto v:row)cout<<v<<" ";
       cout<<"\n";
    }
    break;
  }
  swap(todo,blocks);
 }
}
