// All 49-bit sources Delta (lambda x. x (x B)), allowing x to occur in B.
#define main literal49_entrypoint
#include "literal49.cpp"
#undef main

bool captures_x(int t, int depth=1) {
    if (t<Vars) return t==depth;
    auto [f,a] = nodes[t];
    return a ? captures_x(f,depth) || captures_x(a,depth)
             : captures_x(f,depth+1);
}

int main() {
    int delta=add(add(1,1));
    int tail=add(1,0);
    int src=add(delta,add(add(1,tail)));
    tmpstart=nodes.size();
    nodes.resize(tmpstart+100);
    int count[2]{}, hard[2]{};
    int64_t top[2]{};
    for (int copies=0; copies<=1; ++copies)
        each(29-16*copies,1,copies,[&](int b){
            int k=captures_x(b);
            ++count[k];
            nodes[tail].a=b;
            auto bits=run(src,2048);
            if(bits<0) {
                ++hard[k];
            } else if(bits>top[k]) top[k]=bits;
            std::cout << code(src) << ' ' << bits << '\n';
        });
    for(int k: {0,1})
        std::cerr << k << " " << count[k] << " " << hard[k] << " " << top[k] << "\n";
    return !std::cout.flush();
}
