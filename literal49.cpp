// Distinct closed 49-bit BLC terms containing at least one literal Church two.
// No result on a resource cutoff. See report 393 and literal49.py.
#include <cassert>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <string>
#include <tuple>
#include <vector>

namespace {
constexpr int Vars = 64;
struct Node { int f, a; }; // positive indices below Vars, binder if a == 0
std::vector<Node> nodes(Vars);

int add(int f, int a = 0) {
    int id = nodes.size();
    nodes.push_back({f, a});
    return id;
}
const int M = add(add(add(2, add(2, 1))));

bool same(int x, int y) {
    if (x < Vars || y < Vars) return x == y;
    auto u = nodes[x], v = nodes[y];
    return same(u.a, v.a) && same(u.f, v.f);
}

std::string code(int x) {
    if (x < Vars) return std::string(x, '1') + "0";
    auto [f, a] = nodes[x];
    return a ? "01" + code(f) + code(a) : "00" + code(f);
}

// n is the cost outside m copies of M. Disallow accidentally making another
// literal M from its constituents. This makes the partition disjoint.
using Args = std::tuple<int, int, int>;
std::map<Args, std::vector<int>> cache;
const std::vector<int>& gen(int n, int d, int m) {
    auto [it, fresh] = cache.try_emplace({n, d, m});
    auto &out = it->second;
    if (!fresh) return out;
    if (n == 0 && m == 1) out.push_back(M);
    if (n < 2) return out;
    if (m == 0 && n <= d + 1) out.push_back(n - 1);
    for (int x : gen(n - 2, d + 1, m)) {
#ifndef LITERAL49_RIGID_HOLE
        if (m == 0 && n == 16 && same(x, nodes[M].f)) continue;
#endif
        out.push_back(add(x));
    }
    for (int i = 0; i <= n - 2; ++i) for (int j = 0; j <= m; ++j) {
        const auto &a = gen(i, d, j);
        if (a.empty()) continue;
        const auto &b = gen(n - 2 - i, d, m - j);
        for (int x : a) for (int y : b) out.push_back(add(x, y));
    }
    return out;
}

// Materialize only small subtrees. Invoke the consumer with each large tree.
constexpr int Cut = 24;
int tmpstart, used;
void each(int n, int d, int m, const std::function<void(int)>& accept) {
    if (n <= Cut) {
        for (int x : gen(n, d, m)) accept(x);
        return;
    }
    if (m == 0 && n <= d + 1) accept(n - 1);
    auto apply = [&](int f, int a) {
        assert(used < 100);
        int id = tmpstart + used++;
        nodes[id] = {f, a};
        accept(id);
        --used;
    };
    each(n - 2, d + 1, m, [&](int f) { apply(f, 0); });
    for (int i = 0; i <= n - 2; ++i) for (int j = 0; j <= m; ++j)
        each(i, d, j, [&](int f) {
            each(n - 2 - i, d, m - j, [&](int a) { apply(f, a); });
        });
}

constexpr int cap = 300000;
struct Closure { int t, e; };
struct Env { Closure item; int prev; };
Env heap[cap + 1];
Closure stack[cap + 1];
int gas, pos, sp;
int64_t bits;

// Full leftmost-outermost evaluator. Each transition allocates at most one
// environment cell and pushes at most one argument. Negative t is rigid.
bool walk(int t, int e, int d, int rec = 0) {
    if (rec > 1500) return false;
    int base = sp;
    while (gas-- > 0) {
        if (t < 0) {
            bits += d + t + 2;
            while (sp > base) {
                auto a = stack[--sp];
                bits += 2;
                if (!walk(a.t, a.e, d, rec + 1)) return false;
            }
            return true;
        }
        if (t < Vars) {
            for (int j = 1; j < t; ++j) e = heap[e].prev;
            assert(e > 0);
            auto v = heap[e].item;
            e = v.e;
            t = v.t;
        } else {
            auto [f, a] = nodes[t];
            t = f;
            if (a) stack[sp++] = {a, e};
            else {
                Closure arg;
                if (sp > base) arg = stack[--sp];
                else {
                    bits += 2;
                    arg = {-(++d), 0};
                }
                heap[++pos] = {arg, e};
                e = pos;
            }
        }
    }
    return false;
}

int64_t run(int x, int limit) {
    pos = sp = 0;
    bits = 0;
    gas = limit;
    return walk(x, 0, 0) ? bits : -1;
}

int read(const std::string& s, size_t &i, int d = 0) {
    if (s.at(i) == '1') {
        int n = 0;
        while (s.at(i++) == '1') ++n;
        if (n > d) throw std::invalid_argument("scope");
        return n;
    }
    ++i;
    if (s.at(i++) == '0') return add(read(s, i, d + 1));
    int f = read(s, i, d);
    return add(f, read(s, i, d));
}
}

#ifndef LITERAL49_NO_MAIN
int main(int argc, char **argv) {
    if (argc == 2 && std::string(argv[1]) == "refine") {
        std::string b;
        while (std::cin >> b) {
            if (b.size() != 49) return 1;
            size_t i = 0;
            int x = read(b, i);
            if (i != b.size() || code(x) != b) return 1;
            std::cout << b << " " << run(x, cap) << "\n";
        }
        return !std::cin.eof();
    }
    if (argc != 1) return 1;
    tmpstart = nodes.size();
    nodes.resize(tmpstart + 100);
    for (int m = 1; m <= 2; ++m) {
        int count = 0, hard = 0;
        int64_t top = 0;
        each(49 - 16*m, 0, m, [&](int x) {
            ++count;
            auto size = run(x, 8192);
            if (size < 0) {
                ++hard;
                std::cout << code(x) << "\n";
            } else if (size > top) top = size;
        });
        std::cerr << m << " " << count << " " << hard << " " << top << "\n";
    }
    return !std::cout.flush();
}
#endif
