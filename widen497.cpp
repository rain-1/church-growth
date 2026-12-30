// Input: rank,program,reduct. Output: rank,proof (none|miss|zero|bound).
// Every success applies to all n >= 12. See report 497.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
using namespace std;

namespace widened {
constexpr int T=12, cap=5000;
enum Tag { Any, Abs, Bad, Id, Zero, F, X, Chain, Wrong, Maybe, Many, Lam, Power };
enum Outcome { none, bound, zero, miss };
const char *name[]={"none","bound","zero","miss"};
struct Node { int kind,left,right; unsigned live; };
struct Item { Tag tag; int mask,code,env; };
struct Cell { int hd,tl; };
struct Engine {
    Node nodes[512];
    int nn;
    bool extras;
    Item items[cap+64];
    Cell cells[cap*32+4];
    int next,link,fuel,period,mod;
    static constexpr int id=12, z=13, f=14, x=15, chain=16;
    static constexpr int wrong=17, maybe=21, num=25, first=31;
    Engine(){
        for(int i=0;i<4;i++){
            items[i]={Any,i,0,0};
            items[i+4]={Abs,i,0,0};
            items[i+8]={Bad,i,0,0};
            items[i+wrong]={Wrong,i,0,0};
            items[i+maybe]={Maybe,i,0,0};
        }
        items[id]={Id,0,0,0};
        items[z]={Zero,0,0,0};
        items[f]={F,1,0,0};
        items[x]={X,2,0,0};
        items[chain]={Chain,3,0,0};
        for(int i=0;i<6;i++) items[num+i]={Many,0,i,0};
    }
    int parse(const char *&s,int d){
        if(nn>=512 || d>=32) exit(3);
        int i=nn++;
        if(*s=='1'){
            int k=-1;
            while(*s=='1'){s++; k++;}
            if(*s++!='0'||k>=d) exit(4);
            nodes[i]={k,0,0,1u<<k};
        }else{
            if(*s++!='0') exit(5);
            char b=*s++;
            if(b!='1'&&b!='0') exit(6);
            int l=parse(s,d+(b=='0'));
            if(b=='0') nodes[i]={-1,l,0,nodes[l].live>>1};
            else {
                int r=parse(s,d);
                nodes[i]={-2,l,r,nodes[l].live|nodes[r].live};
            }
        }
        return i;
    }
    int mk(Tag tag,int mask,int code,int env){
        if(next>=cap+first) return mask;
        items[next]={tag,mask,code,env};
        return next++;
    }
    int cons(int hd,int tl){
        if(link>=cap*32) abort();
        cells[++link]={hd,tl};
        return link;
    }
    int support(int e,unsigned live){
        int m=0;
        for(;live;live>>=1,e=cells[e].tl)
            if(live&1) m|=items[cells[e].hd].mask;
        return m;
    }
    bool abstraction(Tag t){
        return t==Zero||t==Id||t==Many||t==Abs||t==Power||t==Lam;
    }
    bool bad(Tag t){
        return abstraction(t)||t==Bad||t==Wrong||t==F;
    }
    int merge_env(int a,int b,unsigned live){
        if(!live||a==b) return a;
        int h=cells[a].hd;
        if(live&1) h=merge(h,cells[b].hd);
        int q=merge_env(cells[a].tl,cells[b].tl,live>>1);
        if(h==cells[a].hd&&q==cells[a].tl) return a;
        return cons(h,q);
    }
    // Return a if its shape covers b, otherwise return a common super-shape.
    int merge(int a,int b){
        if(a==b) return a;
        auto u=items[a],v=items[b];
        int m=u.mask|v.mask;
        if(--fuel<0 || u.tag==Any || v.tag==Any) return m;
        if(u.tag==v.tag&&u.code==v.code){
            if(u.tag==Power){
                int h=merge(u.env,v.env);
                return h==u.env?a:mk(Power,m,u.code,h);
            }
            if(u.tag==Lam){
                int e=merge_env(u.env,v.env,nodes[u.code].live);
                return e==u.env?a:mk(Lam,m,u.code,e);
            }
            if(u.tag==Wrong) return wrong+m;
            if(u.tag==Maybe) return maybe+m;
        }
        if(abstraction(u.tag)&&abstraction(v.tag)) return 4+m;
        if(bad(u.tag)&&bad(v.tag)) return 8+m;
        return m;
    }
    int run(int i,int env){
        Node v=nodes[i];
        if(--fuel<0) return support(env,v.live);
        if(v.kind>=0){
            for(int j=0;j<v.kind;j++) env=cells[env].tl;
            return cells[env].hd;
        }
        if(v.kind==-1){
            auto b=nodes[v.left];
            if(b.kind==0) return id;
            if(b.kind==-1&&nodes[b.left].kind==0) return z;
            if(extras && b.kind==-2 && nodes[b.right].kind==0 && nodes[b.left].kind>0){
                // This eta-shaped wrapper contracts by beta alone when
                // its operator is known to reduce to a lambda.
                int q=env;
                for(int j=1;j<nodes[b.left].kind;j++) q=cells[q].tl;
                int h=cells[q].hd;
                if(abstraction(items[h].tag)) return h;
            }
            return mk(Lam,support(env,v.live),i,env);
        }
        int g=run(v.left,env);
        if(items[g].tag==Any)
            return items[g].mask | support(env,nodes[v.right].live);
        int y=run(v.right,env);
        return act(g,y);
    }
    int repeat(int h,int y,int k){
        while(k--) y=act(h,y);
        return y;
    }
    int power(int h,int y,int r){
        const int p=period;
        // A state after a small prefix, followed by arbitrarily many
        // blocks of length p and a final suffix of known length.
        for(int i=0;i<=4 && fuel>0;i++){
            int w=y;
            for(int j=0;j<4 && fuel>0;j++){
                int a=repeat(h,w,p);
                int b=merge(w,a);
                if(b==w){
                    int suffix=(r-i+6)%p;
                    while(suffix+p<=min(T-i,3)) suffix+=p;
                    return repeat(h,w,suffix);
                }
                if(j==0) y=p==1?a:act(h,y);
                if(i<3||items[b].tag==Any) break;
                w=b;
            }
        }
        // No invariant? Discard an arbitrary prefix, keeping only the
        // support of the two rigid variables. Last 3 updates are certain.
        return repeat(h,items[h].mask|items[y].mask,3);
    }
    int act(int g,int y){
        auto a=items[g],b=items[y];
        int m=a.mask|b.mask;
        if(--fuel<0) return m;
        switch(a.tag){
        case Id:return y;
        case Zero:return id;
        case Many:
            if(y==id||y==z) return y;
            if(b.tag==Many){
                // Positive powers modulo 6 alternate with period 2.
                return num+(a.code%2? b.code:b.code*b.code%mod);
            }
            if(extras && b.tag==Power)
                return mk(Power,m,(a.code*b.code)%mod,b.env);
            if(extras && b.tag==Lam && !(nodes[nodes[b.code].left].live&1)) return y;
            return mk(Power,m,a.code,y);
        case F:
            if(y==x||y==chain) return chain;
            return (b.tag==Any||b.tag==Maybe)?maybe+m:wrong+m;
        case X:case Chain:case Wrong:case Maybe:return wrong+m;
        case Lam:return run(nodes[a.code].left,cons(y,a.env));
        case Power:return power(a.env,y,a.code);
        default:return m;
        }
    }
    Outcome judge(int p,int modulo,int r,int budget){
        period=p; mod=modulo; next=first; link=0; fuel=budget;
        int h=act(run(0,0),num+r);
        if(h==z) return zero;
        if(h>=num&&h<first) return bound;
        if(h==id) return miss;
        if(items[h].tag==Any) return none;
        if(extras && items[h].tag==Power){
            // The first step on f must not simply forward it at the head.
            // If that step loses f entirely, no positive numeral can result.
            int saved=fuel,sn=next,sl=link;
            fuel=min(fuel,80);
            int k=act(items[h].env,f);
            auto b=items[k];
            if(!(b.mask&1)) return zero;
            if(b.tag==F||b.tag==Wrong||b.tag==Maybe) return miss;
            auto c=items[act(k,x)];
            if(!(c.mask&2)||abstraction(c.tag)) return miss;
            if(!(c.mask&1)) return zero;
            if(c.tag==Chain && abstraction(b.tag)) return bound;
            fuel=saved; next=sn; link=sl;
        }
        h=act(h,f);
        if(!(items[h].mask&1)) return zero;
        if(items[h].tag==Any) return none;
        h=act(h,x);
        auto u=items[h];
        if(!(u.mask&2)||bad(u.tag)) return miss;
        if(!(u.mask&1)) return zero;
        return u.tag==Chain?bound:none;
    }
    Outcome solve(const char *s,int level){
        extras=level>=2;
        nn=0;
        parse(s,0);
        if(*s) exit(8);
        Outcome best=judge(1,1,0,300);
        if(best||level%2==0) return best;
        for(int p:{2,3,6}){
            int m=p==2?2:6;
            Outcome answer=miss;
            for(int r=0;r<m&&answer;r++)
                answer=min(answer,judge(p,m,r,1100));
            if(answer) return answer;
        }
        return judge(1,1,0,1800);
    }
} engine;
}
int main(int argc,char **argv){
    using namespace widened;
    char line[2048];
    int level=argc>1?atoi(argv[1]):1;
    if(level<0 || level>3) return 1;
    if(!fgets(line,sizeof(line),stdin) || strcmp(line,"rank,program,reduct\n")) return 1;
    puts("rank,proof");
    long long counts[4]={};
    while(fgets(line,sizeof(line),stdin)){
        char *end=strchr(line,'\n');
        if(!end) return 2;
        *end=0;
        char *src=strchr(line,',');
        if(!src) return 2;
        *src++=0;
        char *rep=strchr(src,',');
        if(!rep) return 2;
        *rep++=0;
        Outcome a=engine.solve(src,level);
        if(!a&&strcmp(src,rep)) a=engine.solve(rep,level);
        counts[a]++;
        printf("%s,%s\n",line,name[a]);
    }
    for(int k=0;k<4;k++) fprintf(stderr,"%s=%lld ",name[k],counts[k]);
    fputc('\n',stderr);
    return ferror(stdin)||ferror(stdout)?1:0;
}
