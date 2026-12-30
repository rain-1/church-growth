// Discover high-order iteration in the candidate streams from wild44.cpp.
// The routing labels are heuristic. No negative decision uses this pass.
#ifndef WILD_FUSED
#define main census_main
#include "scan44.cpp"
#undef main
#endif
#include <cstring>

namespace m {
enum { U, N, P, T, B, Id, Cl };
struct Value { int s, e; };
struct Ctx {
  Value values[530], links[530];
  int budget, nv, ne, level, parity;
  int act(int f, int x) {
    if(--budget<0 || !f) return U;
    if(f==Id) return x;
    if(f==N){
      if(x==Id || (x>=N && x<=B) || (x>=Cl && values[x].s<0)) return x;
      if(!x) return U;
      values[nv]={-1,x};
      return nv++;
    }
    if(f<Id) return fits(x,f-1)?f-1:U;
    auto [s,e]=values[f];
    if(s>=0){
      links[++ne]={x,e};
      return run(s,ne);
    }
    for(int peel=0;peel<=2 && budget>0;peel++){
      for(int d=N;d<=level;d++){
        if(!fits(x,d)) continue;
        int w=act(e,d);
        if(fits(w,d) || (parity==(peel&1) && fits(act(e,w),d))) return d;
      }
      if(peel<2) x=act(e,x);
    }
    return U;
  }
  bool fits(int v, int d) {
    if(!v || --budget<0) return false;
    if(v==N || v==d) return true;
    if(d==N) return false;
    if(v==Id) return true;
    return fits(act(v,d-1),d-1);
  }
  int run(int s,int e){
    if(--budget<0) return U;
    auto &v=nodes[s];
    if(v.kind==A){
      int a=run(v.left,e);
      if(!a) return U;
      int b=run(v.right,e);
      return act(a,b);
    }
    if(v.kind==L){
      if(nodes[v.left].kind==0) return Id;
      values[nv]={v.left,e};
      return nv++;
    }
    for(int i=0;i<v.kind;i++) e=links[e].e;
    return links[e].s;
  }
  bool test(int root,int d,int p){
    budget=480; ne=0; nv=Cl; level=d; parity=p;
    int g=run(root,0);
    return act(g,N)==N;
  }
  int route(int s,int p){
    for(int d=N;d<=B;d++) if(test(s,d,p)) return d;
    return U;
  }
} ctx;

int order(int s,int& a,int& e,int& o){
    a=ctx.route(s,-1);
    e=a?0:ctx.route(s,0);
    o=a?0:ctx.route(s,1);
    return max(a,max(e,o));
}
int nextnode;
int parse(const char *&b,int depth){
  if(nextnode>=500 || depth>=500) exit(21);
  int s=nextnode++;
  if(*b=='1'){
    int k=-1;
    while(*b=='1') { ++b; ++k; }
    if(*b++!='0' || k>=depth) exit(22);
    nodes[s]={k};
  } else {
    if(*b++!='0') exit(23);
    char c=*b++;
    if(c!='0' && c!='1') exit(24);
    int l=parse(b,depth+(c=='0'));
    if(c=='1') nodes[s]={A,l,parse(b,depth)};
    else nodes[s]={L,l};
  }
  return s;
}
}
#ifndef WILD_FUSED
int main(int argc,char**argv){
  using namespace m;
  char line[1024];
  long long counts[8]={};
  while(fgets(line,sizeof(line),stdin)){
    char *end=strchr(line,'\n');
    if(!end) return 3;
    *end=0;
    char *p=strchr(line,',');
    if(!p || strncmp(p,",0,",3)) return 4;
    char *src=p+3,*rep=strchr(src,',');
    if(!rep) return 5;
    int n=rep-src;
    rep++;
    if(end-rep<n) { counts[0]++; continue; }
    nextnode=0;
    const char *b=rep;
    int s=parse(b,0);
    if(*b) return 6;
    int a,e,o;
    int k=order(s,a,e,o);
    if(k>=T) printf("%s,%d,%d,%d\n",line,a,e,o);
    counts[k+1]++;
  }
  for(int j=0;j<=B+1;j++) fprintf(stderr,"%lld%c",counts[j],j==B+1?'\n':',');
  return ferror(stdin)||ferror(stdout)?7:0;
}
#endif
