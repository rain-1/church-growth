// All exact 49-bit terms with a literal Church numeral >=3.
// Reuse only the syntax arena, encoder and direct evaluator of report 393.
#define main literal49_entrypoint
#include "literal49.cpp"
#undef main
#include <array>

namespace {
std::array<int, 9> numeral;
std::map<Args, std::vector<int>> memo;
int marker;

// Free cost outside exactly 'holes' marked positions (zero or one).
// An unmarked numeral can also arise by ordinary syntax.
const std::vector<int>& contexts(int n, int d, int holes) {
    auto [it, fresh] = memo.try_emplace({n, d, holes});
    auto &out = it->second;
    if (!fresh) return out;
    if (!n && holes) out.push_back(marker);
    if (n < 2) return out;
    if (!holes && n <= d+1) out.push_back(n-1);
    for (int body : contexts(n-2, d+1, holes)) out.push_back(add(body));
    for (int i = 0; i <= n-2; ++i) for (int j = 0; j <= holes; ++j) {
        const auto& left = contexts(i, d, j);
        if (left.empty()) continue;
        const auto& right = contexts(n-2-i, d, holes-j);
        for (int x : left) for (int y : right) out.push_back(add(x, y));
    }
    return out;
}

// Syntax generated independently of the marked position has fresh ids.
// Keep only the marking that is leftmost among all literal numerals >=3.
int first(int x) {
    if (x < Vars) return 0;
    auto [f, a] = nodes[x];
    if (!a && f >= Vars && !nodes[f].a) {
        for (int i = 3; i <= 8; ++i)
            if (same(x, numeral[i])) return x;
    }
    int left = first(f);
    return left ? left : first(a);
}
}

int main() {
    int t = 1;
    for (int i = 1; i <= 8; ++i) {
        t = add(2, t);
        numeral[i] = add(add(t));
    }
    size_t base = nodes.size();
    for (int m = 3; m <= 8; ++m) {
        memo.clear();
        nodes.resize(base);
        marker = numeral[m];
        const auto& terms = contexts(49-(5*m+6), 0, 1);
        int accepted = 0, hard = 0;
        int64_t top = 0;
        for (int x : terms) {
            if (first(x) != marker) continue;
            ++accepted;
            int64_t val = run(x, 8192);
            if (val < 0) {
                ++hard;
                std::cout << m << ' ' << code(x) << '\n';
            } else if (val > top) top = val;
        }
        std::cerr << m << ' ' << terms.size() << ' ' << accepted << ' '
                  << hard << ' ' << top << '\n';
    }
    return !std::cout.flush();
}
