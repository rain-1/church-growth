// Finite induction for row 38. See report 241.
// A block is single or long (count >= n with the parity of n).
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Height = std::uint16_t;
constexpr Height missing = UINT16_MAX;

struct Pair {
    Height h[2][2] = {{missing, missing}, {missing, missing}};
};

struct Table {
    // At maximum m store (m,j),(j,m) interleaved by j < m, then (m,m).
    struct Row {
        std::vector<Pair> cells;
        std::vector<int> index;
    };
    std::vector<Row> rows;
    static constexpr int chunk = 64;
    struct Pattern {
        int arg = 0, offset = 0;
        int value(int i, int j) const {
            return (arg == 1 ? i : arg == 2 ? j : 0) + offset;
        }
    } pattern[6][6][2][2];
    int parity;
    int longest = 0;
    int cycles = 0;
    int unresolved = 0;
    int widest = 0;
    int closest = missing;
    int waves = 0;
    std::uint64_t image_checks = 0;
    std::uint64_t retained = 0;

    explicit Table(int bit) : rows(1), parity(bit) {}

    Pair& at(int i, int j) {
        return i >= j ? rows[i].cells.at(2*j) : rows[j].cells.at(2*i+1);
    }

    Height call(int i, bool p, int j, bool q) {
        if (i == missing || j == missing) return missing;
        if (!i) return j;
        if (!j) q = true;
        auto& row = rows[std::max(i,j)];
        int pos = i >= j ? 2*j : 2*i+1;
        if (row.index.empty()) return row.cells[pos].h[p][q];
        int base = row.index[pos/chunk];
        if (base >= 0) return row.cells[base + pos%chunk].h[p][q];
        return pattern[i%6][j%6][p][q].value(i,j);
    }

    // Guess 0 or an offset from one operand using a small square.
    // This is only a codec. Never extrapolate to an unchecked cell.
    void train() {
        for (int i=120; i<126; ++i)
            for (int j=150; j<156; ++j)
                for (int p=0; p<2; ++p)
                    for (int q=0; q<2; ++q) {
                        int v = call(i,p,j,q);
                        if (v == 0 || v == missing) continue;
                        pattern[i%6][j%6][p][q] = v < 135 ? Pattern{1,v-i} : Pattern{2,v-j};
                    }
    }

    bool matches(int i, int j) {
        for (int p=0; p<2; ++p)
            for (int q=0; q<2; ++q)
                if (at(i,j).h[p][q] != pattern[i%6][j%6][p][q].value(i,j))
                    return false;
        return true;
    }

    void compress(int m) {
        if (m == 155) train();
        auto& row = rows[m];
        if (m > 155) {
            std::vector<Pair> keep;
            for (int lo=0; lo<=m; lo+=chunk/2) {
                bool exact = lo>0;
                for (int j=std::max(lo,1); j<=m && j<lo+chunk/2; ++j) {
                    if (matches(m,j) && (j==m || matches(j,m))) continue;
                    exact = false;
                    widest = std::max(widest,j);
                    if (j>=160) {
                        closest = std::min(closest,m-j);
                        ++waves;
                    }
                }
                row.index.push_back(exact ? -1 : static_cast<int>(keep.size()));
                if (!exact) {
                    auto start = row.cells.begin();
                    keep.insert(keep.end(),start+2*lo,start+std::min(2*m+1,2*lo+chunk));
                }
            }
            row.cells.swap(keep);
        }
        retained += row.cells.size();
    }

    // One transition on a right operand with multiplicity flag q.
    void single(int i, int j, bool q) {
        int k = i-1;
        auto left = call(j,q,k,false);
        auto inner = call(k,false,j,q);
        auto right = call(inner,true,k,false);
        auto v = call(left,true,right,true);
        if (v != missing && (v >= std::max(i,j) || (v&1) != ((1-i%2)*(j%2))))
            throw std::logic_error("height invariant");
        at(i,j).h[false][q] = v;
    }

    // After step 1 all counts are long. A repeated pair two steps apart
    // certifies all later states of either parity. Otherwise decline.
    void power(int i, int j, bool q) {
        Height prev = missing;
        auto cur = call(i,false,j,q);
        auto& dst = at(i,j).h[true][q];
        int m = std::max(i,j);
        for (int step=1; cur!=missing && step<=m; ++step) {
            auto next = call(i,false,cur,true);
            if (next == missing) break;
            if (next == cur || next == prev) {
                longest = std::max(longest,step);
                cycles += (cur != next);
                dst = step%2 == parity ? cur : next;
                return;
            }
            prev = cur;
            cur = next;
        }
        ++unresolved;
    }

    void extend(int m) {
        rows.emplace_back();
        rows.back().cells.resize(2*m+1);
        // All single actions on lower operands first, including numerals.
        for (int j=0; j<m; ++j)
            for (int q=0; q<2; ++q) single(m,j,q);
        for (int j=0; j<m; ++j)
            for (int q=0; q<2; ++q) power(m,j,q);
        // The large operand can now act on each lower child.
        for (int i=1; i<=m; ++i) {
            for (int q=0; q<2; ++q) single(i,m,q);
            for (int q=0; q<2; ++q) power(i,m,q);
        }
    }

    // Independent tests of notes 243 and 246 after filling a whole layer.
    bool graph(int m) {
        if (m%2==0) return true;
        int i = m/2;
        auto R = [&](int a, int b) {
            return call(2*a,false,2*b,false)==0 && call(2*b,false,2*a,false)==0;
        };
        if (i>=2 && R(i-1,i)!=(i%3!=0)) return false;
        if (i>=3 && R(i-2,i)!=(i%3!=2)) return false;
        if (i>=7 && i%3!=1 && !R(i-3,i)) return false;
        if (i>=6 && i%3==0 && !R(i-4,i-1)) return false;
        if (i>=14) {
            for (int j=0; j<=i; ++j) {
                for (int flag=0; flag<2; ++flag) {
                    int r = call(2*i,true,2*j+1,flag);
                    if (r!=2*i-1 && r!=2*i-5) return false;
                    ++image_checks;
                }
            }
        }
        return true;
    }
};

int main(int argc, char **argv) {
    if (argc<2 || argc>3 || (argc==3 && std::string(argv[2])!="--dump")) {
        std::cerr << "usage: feedback_table LIMIT [--dump]\n";
        return 2;
    }
    int limit = std::stoi(argv[1]);
    if (limit < 2 || limit >= missing) return 2;
    for (int bit=0; bit<2; ++bit) {
        Table t(bit);
        for (int m=1; m<=limit; ++m) {
            t.extend(m);
            if (t.call(m,false,0,true) != 0 || t.call(m,false,m,false) != 0 ||
                t.call(m,false,m,true) != 0) {
                std::cerr << "inconclusive numerical column or diagonal at " << m
                          << " parity " << bit << '\n';
                return 1;
            }
            if (m>=3 && m%2) {
                int z = m-1;
                int r = t.call(z,false,m,false);
                if (r != (z%6 ? z-1 : z-5) || t.call(z,false,r,true) != r) {
                    std::cerr << "adjacent conjecture inconclusive at " << z << " parity " << bit << '\n';
                    return 1;
                }
            }
            if (!t.graph(m)) {
                std::cerr << "graph or image test inconclusive at " << m << " parity " << bit << '\n';
                return 1;
            }
            t.compress(m);
            if (argc==3)
                for (int i=1; i<=m; ++i)
                    for (int j=(i==m ? 0 : m); j<=m; ++j) {
                        for (int p=0; p<2; ++p)
                            for (int q=0; q<2; ++q)
                                std::cout << bit << ' ' << i << ' ' << p << ' ' << j << ' ' << q
                                          << ' ' << t.call(i,p,j,q) << '\n';
                    }
        }
        std::cerr << "parity " << bit << " through " << limit << " longest " << t.longest
                  << " two-cycles " << t.cycles << " unresolved " << t.unresolved
                  << " widest " << t.widest << " stored pairs " << t.retained
                  << " exceptions above 159 " << t.waves;
        if (t.waves) std::cerr << " closest gap " << t.closest;
        std::cerr << " image checks " << t.image_checks << '\n';
        if (t.unresolved) return 1;
    }
}
