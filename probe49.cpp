#include <map>
#include <iostream>
#include <stdexcept>
#include <string>

namespace {
constexpr int fuel = 4096, probe = 512;
struct Node { int left, right; }; // zero left denotes variable, zero right binder
struct Closure { int term, env; };
struct Env { Closure arg; int prev; };
Node nodes[128];
Env heap[fuel + probe + 2];
Closure pending[fuel+1], local[probe+4];
int used;
int literal;

int parse(const std::string& s, int& i, int depth) {
    // At most eight iterations fit in a 49-bit numeral. Mark complete subtrees only.
    static const auto numerals = [] {
        std::map<int, std::string> ans;
        std::string code = "0000";
        for (int j = 1; j <= 8; ++j) {
            code += "01110";
            if (j >= 2) ans[j] = code + "10";
        }
        return ans;
    }();
    for (const auto& [n, bits] : numerals)
        if (s.compare(i, bits.size(), bits) == 0) literal |= 1 << n;
    int id = ++used;
    if (s.at(i++) == '1') {
        int n = 1;
        while (s.at(i++) == '1') ++n;
        if (n > depth) throw std::invalid_argument("open term");
        nodes[id] = {0, n};
    } else if (s.at(i++) == '0') {
        nodes[id] = {parse(s, i, depth+1), 0};
    } else {
        int f = parse(s, i, depth);
        nodes[id] = {f, parse(s, i, depth)};
    }
    return id;
}

Closure lookup(int ix, int e) {
    for (int i = 1; i < ix; ++i) e = heap[e].prev;
    return heap[e].arg;
}

int church[5];

struct Machine {
    int sp = 0, cur = fuel, left = probe;
    Closure t;
    Machine(Closure f, int n, bool reverse): t(f) {
        local[reverse ? 0 : 1] = {-1, 0}; // g
        local[reverse ? 1 : 0] = {church[n], 0};
        sp = 2;
    }
    void enter(int level) {
        heap[++cur] = {{-1-level,0}, t.env};
        t = {nodes[t.term].left, cur};
    }
    bool head(int base) {
        while (--left >= 0) {
            if (t.term <= 0) return true;
            auto [l,r] = nodes[t.term];
            if (!l) t = lookup(r, t.env);
            else if (r) {
                local[sp++] = {r,t.env};
                t.term = l;
            } else {
                if (sp == base) return true;
                heap[++cur] = {local[--sp],t.env};
                t = {l,cur};
            }
        }
        return false;
    }
    bool normal(int base, int depth, std::string& seed) {
        if (!head(base) || seed.size() > 160) return false;
        if (t.term > 0) {
            seed += "00";
            enter(depth+1);
            return normal(base,depth+1,seed);
        }
        for (int j=base; j<sp; ++j) seed += "01";
        if (!t.term) seed += '?'; // an ambient variable
        else if (t.term == -1) seed += 'g';
        else {
            seed.append(depth+t.term+2, '1');
            seed += '0';
        }
        while (sp > base) {
            t = local[--sp];
            if (!normal(sp,depth,seed)) return false;
        }
        return true;
    }
    int calls(int& depth, std::string& seed) {
        int count=0;
        while (head(0)) {
            if (t.term == -1 && sp == 1) {
                ++count;
                t = local[--sp];
            } else if (t.term > 0 && !count) {
                enter(++depth);
            } else if (count) {
                if (!normal(0,depth,seed)) seed = "*";
                return count;
            } else return 0;
        }
        return 0;
    }
};


void scan(int root, const std::string& code) {
    int cur = 0, sp = 0, base = 0;
    std::map<std::string,std::pair<int,int>> hits;
    Closure t{root,0};
    for (int k = 0; k < fuel; ++k) {
        if (!t.term) {
            if (!sp) break;
            t = pending[--sp];
            base = sp;
            continue;
        }
        auto [l,r] = nodes[t.term];
        if (!l) t = lookup(r,t.env);
        else if (r) {
            pending[sp++] = {r,t.env};
            t.term = l;
        } else {
            for (int rev: {0,1}) {
                int depth[5]={}, count[5]={};
                std::string seed[5];
                for (int n=2; n<=4; ++n) {
                    count[n]=Machine(t,n,rev).calls(depth[n],seed[n]);
                    if (!count[n] || (n>2 && (depth[n]!=depth[2] || count[n]<=count[n-1]))) break;
                    if (n!=4) continue;
                    std::string label = std::string(rev ? "ng" : "gn") + "\t" + std::to_string(depth[2]);
                    for (int i=2;i<=4;++i) label += "\t"+std::to_string(count[i]);
                    for (int i=2;i<=4;++i) label += "\t"+seed[i];
                    auto& [seen,first] = hits[label];
                    if (!seen++) first=k;
                }
            }
            Closure arg = sp>base ? pending[--sp] : Closure{0,0};
            heap[++cur] = {arg,t.env};
            t = {l,cur};
        }
    }
    for (const auto& [label,v] : hits)
        std::cout << code << '\t' << literal << '\t' << label << '\t' << v.first << '\t' << v.second << '\n';
}
}
int main() {
    int total=0;
    std::cout<<"blc\tliteral_mask\torder\tdepth\tc2\tc3\tc4\ts2\ts3\ts4\thits\tfirst_step\n";
    std::string line;
    while (std::getline(std::cin,line)) {
        if (line.empty() || line[0]!='0') continue;
        std::string s=line.substr(0,line.find(','));
        if (s.size()!=49 || s.find_first_not_of("01")!=std::string::npos)
            throw std::invalid_argument("expected 49 bits");
        ++total;
        used = literal = 0;
        for (int n=2; n<=4; ++n) {
            std::string bits="0000";
            for(int j=0;j<n;++j) bits += "01110";
            int i=0;
            church[n]=parse(bits+"10",i,0);
        }
        literal=0;
        int i=0;
        int root=parse(s,i,0);
        if (i!=49) throw std::invalid_argument("trailing bits");
        scan(root,s);
    }
    std::cerr << "Rows " << total << "\n";
}
