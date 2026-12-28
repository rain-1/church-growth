// Screen application-rooted closed BLC terms with one distinguished Church two.
// See the accompanying report for what these finite probes do and do not show.
#include <cstdlib>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <string>
#include <tuple>
#include <vector>

namespace {
constexpr int M = 1, pair_id = 64;
constexpr int budget = 16384;
struct Node { int left, right; };
// 0, 1 denote inert and marked heads. 2..63 are variables, identified by bit length.
// A negative right child denotes lambda. pair_id codes the application 2 1.
std::vector<Node> nodes(pair_id);
int build(int left, int right = -1) {
    int id = nodes.size();
    nodes.push_back({left, right});
    return id;
}

std::map<std::tuple<int, int, int>, std::vector<int>> memo;
// Exact overhead, enclosing lambdas, number of marked occurrences of M (0 or 1).
const std::vector<int>& gen(int n, int depth, int mask) {
    auto entry = memo.try_emplace({n, depth, mask});
    auto& out = entry.first->second;
    if (!entry.second) return out;
    if (n == 0 && mask == 1) out.push_back(M);
    if (n < 2) return out;
    if (mask == 0 && n <= depth + 1) out.push_back(n);
    for (int x : gen(n - 2, depth + 1, mask)) out.push_back(build(x));
    for (int i = 0; i <= n - 2; ++i) {
        for (int m = 0; m <= mask; ++m) {
            if ((m & mask) != m) continue;
            const auto& a = gen(i, depth, m);
            if (a.empty()) continue;
            const auto& b = gen(n - 2 - i, depth, mask ^ m);
            for (int x : a) for (int y : b) out.push_back(build(x, y));
        }
    }
    return out;
}

// Emit the literal BLC of a witness, including the distinguished numeral.
std::string encode(int id) {
    if (id == M) return "0000011100111010";
    if (id < pair_id) return std::string(id - 1, '1') + "0";
    auto [l, r] = nodes[id];
    return r < 0 ? "00" + encode(l) : "01" + encode(l) + encode(r);
}

struct Closure { int term, env; };
struct Env { Closure value; int prev; };
// Each machine iteration pushes at most one argument and allocates at
// most two environment slots. Three entries at start.
Env envs[2 * budget + 1];
Closure spine[budget + 3];

// Follow the operator in normal order, counting calls of the marked two.
// Expose up to two result binders by supplying fresh inert arguments.
// Code 0 is an inert head, as distinct from the M mark.
struct Probe { int calls, depth, peak; };
Probe probe(int x, int y) {
    int used = 0, sp = 3, calls = 0, peak = 3;
    spine[0] = spine[1] = {0, 0};
    spine[2] = {y, 0};
    Closure c{x, 0};
    for (int gas = 0; gas < budget; ++gas) {
        auto [t,e] = c;
        if (t == 0 || (t == M && sp < 2)) return {0, 0, 0};
        if (t == M) {
            Closure f = spine[--sp];
            Closure a = spine[--sp];
            envs[++used] = {f, 0};
            ++used;
            envs[used] = {a, used - 1};
            spine[sp++] = {pair_id, used};
            c = f;
            ++calls;
        } else if (t < pair_id) {
            for (int j = 2; j < t; ++j) e = envs[e].prev;
            assert(e > 0);
            c = envs[e].value;
        } else {
            auto [l, r] = nodes[t];
            c = {l, e};
            if (r < 0) {
                if (sp == 0) return {0, 0, 0};
                envs[++used] = {spine[--sp], e};
                c.env = used;
            } else {
                spine[sp++] = {r, e};
                peak = std::max(peak, sp);
            }
        }
        if (gas == 511 && calls == 0) return {0, 0, 0};
    }
    return {calls, sp, peak};
}
}
int main(int argc, char **argv) {
    const int limit = argc == 2 ? std::atoi(argv[1]) : 49;
    if (limit < 22 || limit > 52) return 1;
    build(3, 2);
    for (int n = 2; n <= limit - 16; ++n) {
        int count = 0, hits = 0;
        for (int i = 0; i <= n - 2; ++i) {
            for (int m = 0; m < 2; ++m) {
                const auto& a = gen(i, 0, m);
                if (a.empty()) continue;
                const auto& b = gen(n - 2 - i, 0, 1-m);
                for (int x : a) for (int y : b) {
                    ++count;
                    auto p = probe(x,y);
                    if (p.calls < 8) continue;
                    ++hits;
                    std::cout << n+16 << '\t' << p.calls << '\t' << p.depth << '\t' << p.peak
                              << "\t01" << encode(x) << encode(y) << '\n';
                }
            }
        }
        std::cerr << n+16 << ' ' << count << ' ' << hits << '\n';
    }
}
