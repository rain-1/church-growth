// Search arbitrary closed lambda contexts around one H and one M.
// g++ -std=c++17 -O3 cheap_search.cpp -o /tmp/cheap_search
// /tmp/cheap_search | python3 cheap_search.py --search
#include <cassert>
#include <iostream>
#include <map>
#include <string>
#include <tuple>
#include <vector>

namespace {
constexpr int H = 0, M = 1, pair_id = 64;
constexpr int budget = 1024, overhead = 82 - 39 - 16;
struct Node { int left, right; };
// 0, 1 are marks. 2..63 are variables, identified by bit length.
// A negative right child denotes lambda. pair_id codes the application 2 1.
std::vector<Node> nodes(pair_id);
int build(int left, int right = -1) {
    int id = nodes.size();
    nodes.push_back({left, right});
    return id;
}

std::map<std::tuple<int, int, int>, std::vector<int>> memo;
// Exact overhead, enclosing lambdas, mask of marks used (1=H, 2=M).
const std::vector<int>& gen(int n, int depth, int mask) {
    auto entry = memo.try_emplace({n, depth, mask});
    auto& out = entry.first->second;
    if (!entry.second) return out;
    if (n == 0 && (mask == 1 || mask == 2)) out.push_back(mask - 1);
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

// Emit the literal BLC of a witness, including the two marks.
std::string encode(int id) {
    if (id == H) return "000000000101010101101111011110111011010";
    if (id == M) return "0000011100111010";
    if (id < pair_id) return std::string(id - 1, '1') + "0";
    auto [l, r] = nodes[id];
    return r < 0 ? "00" + encode(l) : "01" + encode(l) + encode(r);
}

struct Closure { int term, env; };
struct Env { Closure value; int prev; };
// Each machine iteration pushes at most one argument and allocates at
// most two environment slots. The outer application supplies one argument.
Env envs[2 * budget + 1];
Closure spine[budget + 1];
int gas, used, sp;
std::string result;
enum Outcome { pure, lambda, cutoff };

// Read back a tree of marks with Krivine closures. Stop at a lambda
// without an argument. In mode expand, also contract saturated M f x.
Outcome nf(Closure c, bool expand, int base) {
    while (gas++ < budget) {
        auto [t, e] = c;
        if (t == M && expand && sp - base >= 2) {
            Closure f = spine[--sp];
            Closure x = spine[--sp];
            envs[++used] = {f, 0};
            ++used;
            envs[used] = {x, used - 1};
            spine[sp++] = {pair_id, used}; // f x
            c = f;
        } else if (t == H || t == M) {
            result += std::string(sp - base, '*');
            result += t == M ? 'M' : 'H';
            while (sp > base) {
                --sp;
                Outcome status = nf(spine[sp], expand, sp);
                if (status != pure) return status;
            }
            return pure;
        } else if (t < pair_id) {
            for (int j = 2; j < t; ++j) e = envs[e].prev;
            assert(e > 0);
            c = envs[e].value;
        } else {
            auto [l, r] = nodes[t];
            c = {l, e};
            if (r < 0) {
                if (sp == base) return lambda;
                envs[++used] = {spine[--sp], e};
                c.env = used;
            } else {
                spine[sp++] = {r, e};
            }
        }
    }
    return cutoff;
}
} // namespace

int main() {
    build(3, 2);
    for (int mode : {0, 1}) {
        int totals[3] = {};
        for (int n = 2; n <= overhead; ++n) {
            std::map<std::string, std::string> hits;
            // A root lambda would fail the readback criterion immediately.
            for (int i = 0; i <= n - 2; ++i) {
                for (int m = 0; m < 4; ++m) {
                    const auto& a = gen(i, 0, m);
                    if (a.empty()) continue;
                    const auto& b = gen(n - 2 - i, 0, 3 ^ m);
                    for (int x : a) for (int y : b) {
                        sp = gas = used = 0;
                        result.clear();
                        spine[sp++] = {y, 0};
                        Outcome s = nf({x, 0}, mode, 0);
                        ++totals[s];
                        if (s == pure && result.find('H') != std::string::npos
                                      && result.find('M') != std::string::npos
                                      && hits.count(result) == 0)
                            hits.emplace(result, "01" + encode(x) + encode(y));
                    }
                }
            }
            for (const auto& [tree, blc] : hits) {
                assert(int(blc.size()) == n + 55);
                std::cout << mode << '\t' << tree << '\t' << blc << '\n';
            }
        }
        std::cerr << "mode " << mode << "  pure " << totals[pure]
                  << "  lambda " << totals[lambda] << "  cutoff " << totals[cutoff] << '\n';
    }
}
