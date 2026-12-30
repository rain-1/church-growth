// A bounded record via a finite weighted graph. See report 495.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <iterator>
#include <csetjmp>
using namespace std;

#ifdef PORTFOLIO
#define main widening_cli
#include "widen497.cpp"
#undef main
#endif
namespace path495 {
// Node 0 denotes the grammar choice. Its two alternatives may refer to 0.
enum { APP=-1, LAM=-2, ALT=-3, F=-4, X=-5 };
struct Node { int kind,left,right; unsigned mask; } tree[512];
int nt, letter, last;
int add(int k,int a=0,int b=0){
    if(nt>=512 || k>=30) exit(20);
    unsigned mask = k>=0 ? 1u<<k : k==APP ? tree[a].mask|tree[b].mask
                         : k==LAM ? tree[a].mask>>1 : 0;
    tree[nt]={k,a,b,mask};
    return nt++;
}
int parse(const char *&s,int d=0){
    if(*s=='1'){
        int k=-1;
        while(*s=='1'){k++;s++;}
        if(k>=d || *s++!='0') exit(21);
        return add(k);
    }
    if(*s++!='0') exit(22);
    char c=*s++;
    if(c=='0') return add(LAM,parse(s,d+1));
    if(c!='1') exit(23);
    int l=parse(s,d);
    return add(APP,l,parse(s,d));
}
// The optional reduct can have many more binders than the source.
bool shallow(const char *&s,int d=0){
    if(d>=30) return false;
    if(*s=='1'){
        while(*s=='1') s++;
        if(*s++!='0') exit(24);
        return true;
    }
    if(*s++!='0') exit(25);
    char c=*s++;
    if(c=='0') return shallow(s,d+1);
    if(c!='1') exit(26);
    return shallow(s,d) && shallow(s,d);
}
int input(int p,int q){
    letter=add(F);
    last=add(X);
    int f=add(1), z=add(0);
    tree[0]={ALT,0,0,3};
    while(q--) z=add(APP,f,z);
    int loop=add(APP,f,0);
    tree[0]={ALT,z,loop,3};
    int a=0;
    while(p--) a=add(APP,f,a);
    return add(LAM,add(LAM,a));
}

constexpr int MAX=8192, S=18;
jmp_buf cutoff;
struct Env { uint16_t data[32]; };
struct Frame {
    int depth, len, over;
    uint16_t a[S];
    void push(int v,int width){
        if(!width || width>S) abort();
        if(len==width){
            over=1;
            memmove(a,a+1,(--len)*sizeof(a[0]));
        }
        a[len++]=v;
    }
    bool eq(const Frame &b)const{
        return depth==b.depth && len==b.len && over==b.over &&
               !memcmp(a,b.a,len*sizeof(a[0]));
    }
};
struct Addr { int node, next, envs, uses; uint32_t hash, sub; };
struct Val { int next; Env env; };
struct State { int addr,next,edges; Frame f; };
struct Task { int state, val; };
struct Edge { int to,next,w; };
struct Machine {
    Addr addr[MAX];
    Val vs[MAX];
    State states[MAX];
    Edge edges[2*MAX];
    Task todo[MAX];
    int nodeStart[512], top, na,nv,ns,ne,done,limit,width,depth,success;
    int serial, disc[MAX],lo[MAX], dist[MAX],stack[MAX],sp;
    void queue(int i,int v){
        if(top>=limit) longjmp(cutoff,1);
        todo[top++]={i,v};
    }
    int ref(int s,const Env &e){
        const auto &t=tree[s];
        if(t.kind>=0) return e.data[t.kind];
        uint32_t hash=0,sub=0;
        for(unsigned b=t.mask;b;b&=b-1){
            auto &a=addr[e.data[__builtin_ctz(b)]];
            sub=65599u*sub+a.node+1u;
            if(depth>1) hash=1000003u*hash+65599u*(a.node+1u)+a.sub;
        }
        if(depth==1) hash=sub;
        int j=nodeStart[s];
        // Merging projection hash collisions is safe. Every distinct
        // environment is retained, even when keys collide.
        while(j && addr[j].hash!=hash) j=addr[j].next;
        if(!j){
            if(++na>=MAX) longjmp(cutoff,1);
            addr[j=na]={s,nodeStart[s],0,0,hash,sub};
            nodeStart[s]=j;
        }
        auto &a=addr[j];
        for(int v=a.envs;v;v=vs[v].next){
            unsigned b=t.mask;
            for(;b;b&=b-1){
                int k=__builtin_ctz(b);
                if(vs[v].env.data[k]!=e.data[k]) break;
            }
            if(!b) return j;
        }
        if(++nv>=MAX) longjmp(cutoff,1);
        vs[nv]={a.envs,e};
        a.envs=nv;
        for(int i=a.uses;i;i=states[i].next) queue(i,nv);
        return j;
    }
    void link(int i,int j,int w){
        if(++ne>=2*MAX) longjmp(cutoff,1);
        edges[ne]={j,states[i].edges,w};
        states[i].edges=ne;
    }
    void use(int from,int j,const Frame &f,int w=0){
        auto &a=addr[j];
        int i=a.uses;
        for(;i;i=states[i].next) if(states[i].f.eq(f)) break;
        if(!i){
            if(++ns>=MAX) longjmp(cutoff,1);
            states[i=ns]={j,a.uses,0,f};
            a.uses=i;
            for(int v=a.envs;v;v=vs[v].next) queue(i,v);
        }
        if(from) link(from,i,w);
    }
    void expand(int i,int s,Env e,Frame f){
        for(;;){
            auto t=tree[s];
            if(t.kind>=0) return use(i,e.data[t.kind],f);
            switch(t.kind){
            case ALT:
                use(i,ref(t.left,e),f);
                use(i,ref(t.right,e),f);
                return;
            case APP:
                f.push(ref(t.right,e),width);
                s=t.left;
                break;
            case LAM: {
                int x;
                if(f.len) x=f.a[--f.len];
                else if(f.over) longjmp(cutoff,1);
                else if(f.depth==2) return;
                else x=ref(f.depth++ ? last : letter,Env{});
                s=t.left;
                unsigned n=tree[s].mask;
                if(n>1) memmove(e.data+1,e.data,(31-__builtin_clz(n))*sizeof(e.data[0]));
                e.data[0]=x;
                break;
            }
            case F:
                if(f.depth==2 && f.over && !f.len) longjmp(cutoff,1);
                if(f.depth==2 && !f.over && f.len==1){
                    int j=f.a[0]; f.len=0;
                    use(i,j,f,1);
                }
                return;
            case X:
                if(f.depth==2 && !f.over && !f.len){ link(i,0,0); success++; }
                return;
            default: abort();
            }
        }
    }
    // Longest path to a successful exit in a nonnegative weighted graph.
    // The value -1 means no path. A productive positive cycle refuses.
    void dfs(int i){
        disc[i]=lo[i]=++serial;
        stack[sp++]=i; dist[i]=-2;
        for(int e=states[i].edges;e;e=edges[e].next){
            int j=edges[e].to;
            if(!j) continue;
            if(!disc[j]){
                dfs(j);
                lo[i]=min(lo[i],lo[j]);
            } else if(dist[j]==-2) lo[i]=min(lo[i],disc[j]);
        }
        if(disc[i]!=lo[i]) return;
        int d=-1,orig=sp;
        bool positive=false;
        do {
            int k=stack[--sp];
            for(int e=states[k].edges;e;e=edges[e].next){
                auto v=edges[e];
                // At a component root an outgoing edge to any active
                // vertex necessarily stays inside this component.
                if(!v.to) d=max(d,0);
                else if(dist[v.to]==-2) positive|=v.w;
                else if(dist[v.to]>=0) d=max(d,dist[v.to]+v.w);
            }
        }while(stack[sp]!=i);
        if(positive && d>=0) longjmp(cutoff,1);
        for(int p=sp;p<orig;p++) dist[stack[p]]=d;
    }
    int run(int root,int church,int d,int w,int fuel){
        depth=d; width=w; limit=fuel;
        na=nv=ns=ne=top=done=success=0;
        memset(nodeStart,0,nt*sizeof(int));
        if(setjmp(cutoff)) return -2;
        {
            Env empty{};
            Frame f{};
            f.push(ref(church,empty),width);
            use(0,ref(root,empty),f);
            while(done<top){
                auto [i,v]=todo[done++];
                expand(i,addr[states[i].addr].node,vs[v].env,states[i].f);
            }
            if(!success) return -1;
            memset(disc,0,(ns+1)*sizeof(int));
            serial=sp=0;
            dfs(1);
            return dist[1];
        }
    }
} m;

struct Policy { int p,q,d,w,budget; };
Policy policy[]={{1,0,0,4,50},{2,1,1,6,120},{3,0,2,8,300},
                 {0,2,1,5,220},{1,1,2,12,900},{3,3,2,16,2800}};
}
int main(int argc,char **argv){
    using namespace path495;
    int lo=argc>1?atoi(argv[1]):0, hi=argc>2?atoi(argv[2]):3;
    if(lo<0 || lo>=hi || hi>int(size(policy))) return 10;
#ifdef PORTFOLIO
    int mode=argc>3?atoi(argv[3]):2;
    if(mode<0 || mode>3) return 17;
#endif
    char line[2048];
    while(fgets(line,sizeof(line),stdin)){
        if(!strncmp(line,"rank,",5)) continue;
        char *a=strchr(line,','); if(!a) return 11;
        char *b=strchr(a+1,','); if(!b) return 12;
        char *end=strchr(b+1,'\n'); if(!end) return 13;
        *end=*a=*b=0;
        const char *check=b+1;
        if(!shallow(check)) b=a;  // use the original alone
        const char *src=a+1, *rep=b+1;
#ifdef PORTFOLIO
        auto w=widened::engine.solve(a+1,mode);
        if(!w && strcmp(a+1,b+1)) w=widened::engine.solve(b+1,mode);
        if(w){
            printf("%s,%d,0,-2,0\n",line,-1-int(w));
            continue;
        }
#endif
        nt=1;
        int root=parse(src); if(*src) return 14;
        int other=parse(rep); if(*rep) return 15;
        int base=nt;
        bool found=false;
        for(int k=lo;k<hi && !found;k++){
            auto [p,q,d,w,budget]=policy[k];
            nt=base;
            int church=input(p,q);
            for(int flip=0;flip<=(strcmp(a+1,b+1)!=0);flip++){
                int result=m.run(flip?other:root,church,d,w,budget);
                if(result!=-2){
                    printf("%s,%d,%d,%d,%d\n",line,k,flip,result,m.top);
                    found=true;
                    break;
                }
            }
        }
        if(!found) printf("%s,-1,0,-2,0\n",line);
    }
    return ferror(stdin)||ferror(stdout)?16:0;
}
