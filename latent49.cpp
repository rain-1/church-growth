// Scan the Lambweh remaining49.csv snapshot for runtime Church twos.
// g++ -std=c++17 -O3 -Wall -Wextra -pedantic latent49.cpp -o /tmp/latent49
// gzip -dc ../lambweh/results/sweep/remaining49.csv.gz | /tmp/latent49
#include <iostream>
#include <stdexcept>
#include <string>

namespace {
constexpr int fuel = 4096, probe = 256;
struct Node { int left, right; }; // zero left denotes variable, zero right binder
struct Closure { int term, env; };
struct Env { Closure arg; int prev; };
Node nodes[64];
Env heap[fuel + probe + 2];
Closure pending[fuel+1], local[probe+1];
int used;
bool literal;

int parse(const std::string& s, int& i, int depth) {
    constexpr auto two = "0000011100111010";
    if (s.compare(i, 16, two) == 0) literal = true;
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

// Normalize just enough of a fresh copy of the closure to recognize
// lambda f x. f (f x). Probe bindings live above the main machine's heap.
bool two(Closure t) {
    int binders = 0, calls = 0, sp = 0, cur = fuel;
    for (int k = 0; k < probe; ++k) {
        if (t.term <= 0) {
            if (t.term == -1 && sp == 1 && binders == 2 && calls < 2) {
                ++calls;
                t = local[--sp];
            } else {
                return t.term == -2 && !sp && binders == 2 && calls == 2;
            }
        } else {
            auto [l, r] = nodes[t.term];
            if (!l) t = lookup(r, t.env);
            else if (r) {
                local[sp++] = {r, t.env};
                t.term = l;
            } else {
                Closure arg;
                if (sp) arg = local[--sp];
                else if (binders < 2) arg = {-(++binders), 0};
                else return false;
                heap[++cur] = {arg, t.env};
                t = {l, cur};
            }
        }
    }
    return false;
}

int scan(int root) {
    int cur = 0, sp = 0, base = 0, count = 0;
    Closure t{root, 0};
    for (int k = 0; k < fuel; ++k) {
        if (!t.term) { // rigid head. Visit the next pending argument as a fresh goal.
            if (!sp) break;
            t = pending[--sp];
            base = sp;
            continue;
        }
        auto [l, r] = nodes[t.term];
        if (!l) t = lookup(r, t.env);
        else if (r) {
            pending[sp++] = {r, t.env};
            t.term = l;
        } else {
            if (two(t)) ++count;
            Closure arg = sp > base ? pending[--sp] : Closure{0, 0};
            heap[++cur] = {arg, t.env};
            t = {l, cur};
        }
    }
    return count;
}
} // namespace

int main() {
    int total = 0, examined = 0;
    std::string line;
    while (std::getline(std::cin, line)) {
        if (line.empty() || line[0] != '0') continue;
        std::string s = line.substr(0, line.find(','));
        if (s.size() != 49 || s.find_first_not_of("01") != std::string::npos)
            throw std::invalid_argument("expected 49 bits");
        ++total;
        used = 0;
        literal = false;
        int i = 0;
        int root = parse(s, i, 0);
        if (i != 49) throw std::invalid_argument("trailing bits");
        if (!nodes[root].right || literal) continue;
        ++examined;
        if (int n = scan(root)) std::cout << s << " " << n << "\n";
    }
    std::cerr << "Rows " << total << "  examined " << examined << "\n";
}
