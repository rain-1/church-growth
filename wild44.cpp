// An all-source upper-bound screen, independent of the strict census.
// See report 489. g++ -O3 -std=c++17 wild44.cpp -o wild44
#define main census_main
#include "scan44.cpp"
#undef main
#include <string>
#ifdef WILD_FUSED
#include "wild_mine.cpp"
int bitlength(int s){
  auto &v=nodes[s];
  if(v.kind>=0) return v.kind+2;
  return 2+bitlength(v.left)+(v.kind==A ? bitlength(v.right):0);
}
#endif
namespace wild {
// All bounds apply for input n >= 6. No eta steps.
enum Tag { Any, Identity, Zero, Many, RigidF, RigidX, Chain, Wrong, Maybe, First };
enum { Power=-1, Lambda=-2 };
struct Item { int mode, body, env; };
struct Link { int value, parent; };
struct Engine {
  static constexpr int limit=1200;
  Item items[limit+First+1];
  Link links[limit+1];
  int ni, nl, fuel;
  void reset(int cap) { ni=First; nl=0; fuel=cap; }
  int make(int mode,int body,int env) {
    if (ni>=limit+First) return Any;
    items[ni]={mode,body,env};
    return ni++;
  }
  int lookup(int e,int k) {
    while(k--) e=links[e].parent;
    return links[e].value;
  }
  bool match(int a,int b,int depth=5) {
    if (a==b) return true;
    if (a<First || b<First || depth<=0 || --fuel<0) return false;
    auto u=items[a],v=items[b];
    if(u.mode!=v.mode) return false;
    if(u.mode==Power) return match(u.body,v.body,depth-1);
    if(u.body!=v.body) return false;
    int x=u.env,y=v.env;
    while(x!=y){
      if(!x || !y || !match(links[x].value,links[y].value,depth-1)) return false;
      x=links[x].parent; y=links[y].parent;
    }
    return true;
  }
  int run(int s,int e) {
    if (--fuel<0) return Any;
    auto &v=nodes[s];
    if (v.kind>=0) return lookup(e,v.kind);
    if (v.kind==L) {
      auto &b=nodes[v.left];
      if(b.kind==0) return Identity;
      if(b.kind==L && nodes[b.left].kind==0) return Zero;
      return make(Lambda,v.left,e);
    }
    int g=run(v.left,e);
    if(g==Any) return Any;
    int x=run(v.right,e);
    return act(g,x);
  }
  int act(int g,int x) {
    if(--fuel<0) return Any;
    switch(g) {
    case Any: return Any;
    case Identity: return x;
    case Zero: return Identity;
    case Many:
      if(x==Identity || x==Zero || x==Many) return x;
      return make(Power,x,0);
    case RigidF:
      if(x==RigidX || x==Chain) return Chain;
      return (x==Any || x==Maybe) ? Maybe : Wrong;
    case RigidX: case Chain: case Wrong: case Maybe: return Wrong;
    }
    auto v=items[g];
    if(v.mode==Lambda){
      if(nl>=limit) return Any;
      links[++nl]={x,v.env};
      return run(v.body,nl);
    }
    // A power of a fixed instruction with a count at least six.
    int u=v.body;
    for(int i=0;i<5 && fuel>0;i++) {
      int y=act(u,x);
      if(match(y,x)) return x;
      x=y;
    }
    // An arbitrary prefix followed by two guaranteed final updates.
    int y=act(u,Any);
    return y==Any ? Any : act(u,y);
  }
  int judge(int s, int cap) {
    reset(cap);
    int h=act(run(s,0),Many);
    if(h==Many || h==Zero) return 2;
    if(h==Any) return 0;
    h=act(h,RigidF);
    h=act(h,RigidX);
    if(h==Any || h==Maybe) return 0;
    return (h==RigidX || h==Chain) ? 2 : 3;
  }
} machine;
bool used(int s, int d) {
  if(--visits<0) throw Limit{};
  auto &v=nodes[s];
  if(v.kind==L) return used(v.left,d+1);
  if(v.kind==A) return used(v.left,d) || used(v.right,d);
  return v.kind==d;
}
int easy(int s) {
  if(nodes[s].kind!=L) return 0;
  int b=nodes[s].left;
  if(!used(b,0)) return 1;
  if(nodes[b].kind==L){
    int q=nodes[b].left;
    if(!used(q,0) || (nodes[q].kind==L && nodes[nodes[q].left].kind==L)) return 1;
  }
  return 0;
}
int screen(int &s) {
  top=100; visits=2000;
  s=0;
  try {
    if(easy(s)) return 1;
    if(int k=machine.judge(s,140)) return k;
    for(int i=0;i<12;i++){
      changed=false;
      int t=reduce_once(s);
      if(!changed || !fits(t,80)) break;
      s=t;
    }
    if(s && easy(s)) return 1;
    return machine.judge(s,750);
  } catch(Limit&) {return 0;}
}
}

#ifndef WILD_LIBRARY
int main(int argc,char **argv){
  init();
  if(argc!=4) return 1;
  int n=stoi(argv[1]);
  Rank a=stoull(argv[2]), b=stoull(argv[3]);
  if(n<4 || n>grammar_max || a>b || b>grammar[n][0].count) return 2;
  Rank counts[4]={};
#ifdef WILD_FUSED
  Rank hist[6]={};
#else
  const bool all=getenv("WILD_ALL")!=nullptr;
#endif
  for(Rank r=a;r<b;r++){
    build(0,n,0,r,r!=a);
    int s;
    int k=wild::screen(s);
    counts[k]++;
#ifdef WILD_FUSED
    if(!k) {
      if(s && bitlength(s)<n){ hist[0]++; continue; }
      int d,e,o;
      int order=m::order(s,d,e,o);
      hist[order+1]++;
#ifdef WILD_UNKNOWN
      if(order!=m::U) continue;
#else
      if(order<m::T) continue;
#endif
#else
    if(k==0 || all){
#endif
#ifdef WILD_UNKNOWN
      printf("%llu,",(unsigned long long)r);
#else
      printf("%llu,%d,",(unsigned long long)r,k);
#endif
      encode(0);
      putchar(',');
      encode(s);
#if defined(WILD_FUSED) && !defined(WILD_UNKNOWN)
      printf(",%d,%d,%d",d,e,o);
#endif
      putchar('\n');
    }
  }
  fprintf(stderr,"%d,%llu,%llu",n,(unsigned long long)a,(unsigned long long)b);
  for(auto c:counts) fprintf(stderr,",%llu",(unsigned long long)c);
#ifdef WILD_FUSED
  for(auto c:hist) fprintf(stderr,",%llu",(unsigned long long)c);
#endif
  fputc('\n',stderr);
  return ferror(stdout)||ferror(stderr)?3:0;
}
#endif
