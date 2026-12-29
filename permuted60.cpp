// Generate a marked shell in all 120 orders and associations.
// Reuse the full normal-order closure evaluator from report 393.
#define LITERAL49_NO_MAIN
#include "literal49.cpp"
#include <algorithm>
#include <array>
#include <set>

static size_t skip(const std::string& s, size_t i) {
    if (s.at(i) == '1') {
        while (s.at(i++) == '1') {}
        return i;
    }
    return s.at(i+1) == '0' ? skip(s,i+2) : skip(s,skip(s,i+2));
}

int main(){
    using namespace std;
    array<string,120> rules;
    for (auto& s : rules) {
        if (!(cin>>s) || s.size()!=22 || count(s.begin(),s.end(),'@')!=1) return 1;
    }
    if (set<string>(rules.begin(),rules.end()).size()!=120) return 1;
    int n;
    string ctx;
    int64_t total[65]={}, miss[65]={}, largest[65]={};
    while(cin>>n>>ctx){
        if(n>61 || n<37 || ctx.size()+20!=unsigned(n)) return 1;
        size_t mark=ctx.find('@'), end=skip(ctx,mark+1);
        string b=ctx.substr(mark+1,end-mark-1);
        for (auto& r : rules) {
            auto k=r.find('@');
            string s;
            s.reserve(n);
            s.append(ctx,0,mark).append(r,0,k).append(b).append(r,k+1).append(ctx,end);
            size_t pos=0;
            nodes.resize(M+1);
            int t=read(s,pos);
            if(pos!=s.size() || int(pos)!=n) return 1;
            ++total[n];
            auto z=run(t,8192);
            if(z<0){
                ++miss[n];
                cout<<s<<" "<<(&r-rules.data())<<"\n";
            } else largest[n]=max(largest[n],z);
        }
    }
    for(int j=0;j<=61;j++)if(total[j])
        cerr<<j<<" "<<total[j]<<" "<<miss[j]<<" "<<largest[j]<<"\n";
    return !cin.eof();
}
