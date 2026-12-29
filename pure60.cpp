// Treat M's node id as a distinct rigid hole, allowing real unmarked twos.
#define LITERAL49_NO_MAIN
#define LITERAL49_RIGID_HOLE
#include "literal49.cpp"

using namespace std;
string output;
bool tree(int t,int e,int depth) {
    if (depth>512) throw 1;
    int base = sp;
    while (gas-- > 0) {
        if (t==M) {
            output.append(sp-base,'a');
            output.push_back('h');
            while (sp>base) {
                auto a=stack[--sp];
                if(!tree(a.t,a.e,depth+1)) return false;
            }
            return true;
        }
        if (t<Vars) {
            for(int j=1;j<t;j++)e=heap[e].prev;
            assert(e>0);
            auto v=heap[e].item;
            t=v.t;e=v.e;
        } else {
            auto [f,a]=nodes[t];
            if(a) stack[sp++]={a,e};
            else {
                if(sp==base)return false;
                heap[++pos]={stack[--sp],e};
                e=pos;
            }
            t=f;
        }
    }
    throw 1;
}
string src(int t){
    if(t==M)return "@";
    if(t<Vars)return code(t);
    auto [f,a]=nodes[t];
    return a ? "01"+src(f)+src(a) : "00"+src(f);
}

int main() {
    tmpstart=nodes.size();
    nodes.resize(tmpstart+100);
    for(int n=0;n<=27;n++){
        int all=0,ok=0,unknown=0;
        each(n,0,1,[&](int t){
            all++;sp=pos=0;gas=3000;
            output.clear();
            try{
                if(tree(t,0,0)){
                    ok++;
                    cout<<output<<' '<<src(t)<<"\n";
                }
            }catch(int){unknown++;cout<<"? "<<src(t)<<"\n";}
        });
        cerr<<n<<' '<<all<<' '<<ok<<' '<<unknown<<' '<<n+33<<"\n";
    }
}
