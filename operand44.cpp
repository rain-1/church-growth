// The operand table of reports/273-operand.md, for 44-bit row 1963.
// c++ -std=c++17 -O3 operand44.cpp -o /tmp/operand44 && /tmp/operand44
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
void check(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

std::string program() {
    // Inside G, de Bruijn indices 0,1,2 denote b,a,m. Outside it 0 is m.
    auto app = [](const std::string& f, const std::string& x) {
        return "01" + f + x;
    };
    const std::string m = "10";
    const auto g = "0000" + app(app(app("10", "110"), "1110"), "110");
    return "00" + app(app(app(app(app(m, m), g), m), m), m);
}

int height(int n) {
    int q = 1;
    for (int i = 0; i < n; ++i) q *= n;
    return q;
}

// State j for 0 <= j <= h means a large numeral if j=0, otherwise
// an iterate of X_j with a large count. Large means tower height >= 2.
// bare(j) means X_j itself, with X_0 = M. Outputs are never bare.
class Table {
    const int n, h;
    std::vector<std::vector<int>> f;
    std::vector<int> path;
    int max_tail = 0, max_period = 0;
    std::uint64_t orbits = 0;

    int bare(int j) const { return h + 1 + j; }
    int index(int x) const { return x <= h ? x : x - h - 1; }

    int step(int i, int x) const {
        int y = f.at(i).at(x);
        check(y >= 0, "transition not yet proved");
        return y;
    }

    // Apply X_i a large number of times. Each step is a proved
    // transition. Even the initial bare argument participates in the orbit.
    int iterate(int i, int x) {
        int length = 0;
        for (;;) {
            int tail = 0;
            while (tail < length && path[tail] != x) ++tail;
            if (tail < length) {
                int period = length - tail;
                check(tail <= h, "count may be below orbit tail");
                // At n=2 we require period 1. For 3,4,5 every tower
                // height >= 2 equals n^n modulo 60 (see the report).
                check(period <= (n == 2 ? 1 : 5), "unproved period");
                max_tail = std::max(max_tail, tail);
                max_period = std::max(max_period, period);
                ++orbits;
                return path[tail + (h - tail) % period];
            }
            path.at(length++) = x;
            x = step(i, x);
        }
    }

    // The left side is a result state. The right side is always bare.
    int supply(int y, int j) {
        return y == 0 ? j : iterate(y, bare(j));
    }

    void prove(int i, int u) {
        // X_i U = ((U X_{i-1}) M) X_{i-1}.
        const int j = index(u), a = i - 1;
        int v; // shape of (U X_{i-1}) M
        if (j == 0) {
            if (a == 0) {
                v = 0; // U M M, with all three numerals
            } else if (u == bare(0)) {
                v = bare(0);
                for (int k = 0; k < n; ++k) v = step(a, v);
            } else {
                v = iterate(a, bare(0));
            }
        } else {
            int y = u == bare(j) ? step(j, bare(a)) : iterate(j, bare(a));
            v = supply(y, 0);
        }
        const int result = supply(v, a);
        check(result >= 0 && result < std::max(i, j), "level did not drop");
        f[i][u] = result;
    }

public:
    explicit Table(int input)
        : n(input), h(height(n)), f(h + 1, std::vector<int>(2*h + 2, -1)),
          path(h + 2) {}

    void run() {
        for (int b = 1; b <= h; ++b) {
            for (int j = 0; j < b; ++j) {
                prove(b, bare(j));
                prove(b, j);
            }
            for (int i = 1; i <= b; ++i) {
                prove(i, bare(b));
                prove(i, b);
            }
        }
        int first = step(h, bare(0));
        int second = supply(first, 0);
        std::cout << n << ' ' << h << ' ' << first << ' ' << second << ' '
                  << max_tail << ' ' << max_period << ' ' << orbits << '\n';
        check(n == 5 ? second > 0 : second == 0, "unexpected final shape");
    }
};
} // namespace

int main(int argc, char** argv) {
    try {
        const std::string row = "00010101010110100000010101101101110110101010";
        check(program() == row, "syntax does not encode 44.1963");
        check(argc == 1 || (argc == 2 && argv[1] == row), "expected BLC of 44.1963");
        std::cout << "BLC " << row << "\nn h first second tail period orbits\n";
        for (int n = 2; n <= 5; ++n) Table(n).run();
        std::cout << "First nonnumeral at 5 (0 and 1 by hand in report 273).\n";
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "No certificate: " << e.what() << '\n';
        return 1;
    }
}
