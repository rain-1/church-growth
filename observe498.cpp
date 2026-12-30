// Concrete Church observations for note 498. Inputs are CSV rank,program,reduct.
#define main census_main
#include "scan44.cpp"
#undef main
#include <cstring>

namespace observer {
using pairarg = Closure;
constexpr int offset=100, varf=98, varx=99;
constexpr int stop=-1000000000;
vector<Frame> envs;
vector<pairarg> args;

pairarg close(int s, int e) {
    auto t=nodes[s].kind;
    if(t<0) return {s,e};
    while(t--) e=envs[e].next;
    return envs[e].arg;
}

int test(int n,int cap) {
    int depth=0, len=0, sp=1, used=0;
    args[0]={offset+2,0};
    nodes[offset+3].left=offset+4+n;
    pairarg c={0,0};
    for(int tick=0;tick<cap;tick++) {
        auto [s,e]=c;
        auto& v=nodes[s];
        if(v.kind==L){
            pairarg x;
            if(sp) x=args[--sp];
            else if(depth<2) x={varf+depth++,0};
            else return -1;
            envs[++used]={x,e};
            c=close(v.left,used);
        } else if(v.kind==A){
            args[sp++]=close(v.right,e);
            c=close(v.left,e);
        } else if(v.kind==F && sp==1 && depth==2){
            ++len;
            c=args[--sp];
        } else {
            return v.kind==X && !sp && depth==2 ? len : -1;
        }
    }
    return stop+len;
}
}

int main(int argc,char**argv){
    using namespace observer;
    if(argc!=4) return 1;
    int b=atoi(argv[1]),m=atoi(argv[2]),cap=atoi(argv[3]);
    if(b<4 || b>46 || m<0 || m>=15000 || cap<1 || cap>=-stop-1) return 2;
    observer::envs.resize(cap+4);
    args.resize(cap+4);
    init();
    nodes[varf]={F}; nodes[varx]={X};
    nodes[offset]={1};
    nodes[offset+2]={L,offset+3};
    nodes[offset+3]={L};
    nodes[offset+4]={0};
    for(int i=1;i<=m;i++) nodes[offset+4+i]={A,offset,offset+3+i};
    char buf[2048];
    while(fgets(buf,sizeof buf,stdin)){
        if(!strncmp(buf,"rank,",5)) continue;
        Rank r=strtoull(buf,nullptr,10);
        if(r>=grammar[b][0].count) return 3;
        build(0,b,0,r);
        printf("%llu",(unsigned long long)r);
        for(int i=0;i<=m;i++) {
            int k=test(i,cap);
            if(k==-1) printf(",-");
            else if(k<0) printf(",?%d",k-stop);
            else printf(",%d",k);
        }
        putchar('\n');
    }
    return ferror(stdin)||ferror(stdout)?4:0;
}
