// Fast first pass for the strict Church census. See report 90.
// g++ -O3 -std=c++17 scan44.cpp -o scan44
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;

using Rank = uint64_t;
// Room for the growth scan through 46 bits. The strict census CLI still stops at 44.
constexpr int grammar_max = 46;
struct Choice {
  Rank start, width;
  int left;
};
struct Grammar {
  Rank count = 0;
  int len = 0;
  Choice choices[grammar_max+1];
  void add(int left, Rank a, Rank b) {
    if (a * b) {
      choices[len++] = {count, b, left};
      count += a * b;
    }
  }
} grammar[grammar_max+1][grammar_max/2+1];

void init() {
  for (int n = 2; n <= grammar_max; n++)
    for (int k = 0; k * 2 + n <= grammar_max; k++) {
      auto &g = grammar[n][k];
      if (n <= k + 1)
        g.add(-1, 1, 1);
      if (n >= 4)
        g.add(0, grammar[n - 2][k + 1].count, 1);
      for (int i = 2; i <= n - 4; i++)
        g.add(i, grammar[i][k].count, grammar[n - 2 - i][k].count);
    }
}

// Nodes live in a slot interval of length equal to the subterm bit budget.
// Reuse a previous subtree only when size, depth and rank all match.
enum { L = -1, A = -2, F = -3, X = -4 };
struct Node {
  int kind, left, right, n, k;
  Rank rank;
};
Node nodes[16000];
void build(int s, int n, int k, Rank rank, bool valid = false) {
  auto &v = nodes[s];
  if (valid && v.n == n && v.k == k && v.rank == rank)
    return;
  const auto &g = grammar[n][k];
  int i = 0;
  while (i + 1 < g.len && rank >= g.choices[i + 1].start)
    i++;
  const auto [start, width, a] = g.choices[i];
  Rank r = rank - start;
  bool reuse = valid && v.right == s + 2 + a;
  v = {a < 0 ? n - 2 : a ? A : L, s + 2, s + 2 + a, n, k, rank};
  if (a < 0)
    return;
  if (!a)
    build(s + 2, n - 2, k + 1, r, reuse);
  else {
    build(s + 2, a, k, r / width, reuse);
    build(s + 2 + a, n - 2 - a, k, r % width, reuse);
  }
}

void encode(int s) {
  auto &v = nodes[s];
  if (v.kind >= 0) {
    for (int j = 0; j <= v.kind; j++)
      putchar('1');
    putchar('0');
  } else {
    putchar('0');
    putchar(v.kind == A ? '1' : '0');
    encode(v.left);
    if (v.kind == A)
      encode(v.right);
  }
}

constexpr int budget = 512;
struct Closure {
  int node, env;
};
struct Frame {
  Closure arg;
  int next;
};
Frame frames[budget + 4];
Closure stackargs[budget + 4];
int concrete(int n) {
  // Church input at 50+n, using shared suffixes built in main.
  int depth = 0, sp = 1, used = 0;
  stackargs[0] = {50 + n, 0};
  Closure c = {0, 0};
  for (int i = 0; i < budget; i++) {
    auto &v = nodes[c.node];
    int t = v.kind;
    if (t == L) {
      Closure val;
      if (sp)
        val = stackargs[--sp];
      else if (depth < 2)
        val = {80 + depth++, 0};
      else
        return -1;
      frames[++used] = {val, c.env};
      c = {v.left, used};
    } else if (t == A) {
      stackargs[sp++] = {v.right, c.env};
      c.node = v.left;
    } else if (t >= 0) {
      int j = c.env;
      for (; t; t--)
        j = frames[j].next;
      c = frames[j].arg;
    } else if (t == F && sp == 1 && depth == 2)
      c = stackargs[--sp];
    else
      return t == X && !sp && depth == 2 ? 1 : -1;
  }
  return 0;
}

// Abstract call by value. POS denotes C_j with j>=1. IND is the unknown
// input iterator. FAIL denotes lack of a proof, never a negative result.
enum { FAIL, IND, ID, Z, VAR, END, WORD, POS, OPAQUE, BASE };
struct Val {
  int node, env;
};
Val vals[4096];
struct Env {
  int arg, next;
};
Env envs[4096];
int countv, counte, gas;
int run(int s, int env);
bool probing, opaque;
int recognize(int v);
int makeval(int s, int e) {
  int i = countv++;
  vals[i] = {s, e};
  return i;
}
int act(int g, int x) {
  if (!g || !x || --gas < 0)
    return FAIL;
  if (g == ID)
    return x;
  if (g == Z)
    return ID;
  if (g == VAR)
    return (x == END || x == WORD) ? WORD : (opaque ? OPAQUE : FAIL);
  if (g == IND || g == POS) {
    if (x == Z || x == ID || x == IND || x == POS)
      return x;
    return makeval(g == IND ? -1 : -2, x);
  }
  if (g < BASE)
    return opaque ? OPAQUE : FAIL;
  auto [s, e] = vals[g];
  if (s < 0) {
    int y = act(e, x);
    if (y == x)
      return y;
    int z = act(e, y);
    if (z == y || (s == -1 && z && act(e, z) == z))
      return z;
    return FAIL;
  }
  envs[++counte] = {x, e};
  return run(s, counte);
}
int run(int s, int env) {
  if (--gas < 0)
    return FAIL;
  auto &v = nodes[s];
  if (v.kind == A) {
    int g = run(v.left, env);
    if (!g)
      return FAIL;
    return act(g, run(v.right, env));
  }
  if (v.kind == L) {
    auto &b = nodes[v.left];
    if (b.kind == 0)
      return ID;
    if (b.kind == L && nodes[b.left].kind == 0)
      return Z;
    int r = makeval(v.left, env);
    if (!probing) {
      probing = true;
      int y = recognize(r);
      probing = false;
      if (y)
        return y;
    }
    return r;
  }
  for (int j = v.kind; j; j--)
    env = envs[env].next;
  return envs[env].arg;
}
int recognize(int v) {
  if (v == POS || v == IND || v == Z)
    return v;
  if (v < BASE && v != ID)
    return FAIL;
  int h = act(v, VAR);
  if (h < BASE && h != ID && h != Z && h != IND && h != POS)
    return FAIL;
  int y = act(h, END);
  return y == END ? Z : y == WORD ? POS : FAIL;
}
bool direct(int root = 0, bool probes = false) {
  countv = BASE;
  counte = 0;
  gas = 400;
  opaque = probes;
  probing = !probes;
  int v = act(run(root, 0), IND);
  probing = true;
  return recognize(v) != FAIL;
}
#include "flow44.h"
#include "refine44.h"
int classify() {
  for (int n = 0; n < 2; n++) {
    int r = concrete(n);
    if (r <= 0)
      return r < 0 ? 1 + n : 0;
  }
  if (direct())
    return 9;
  for (int n = 2; n <= 7; n++) {
    int r = concrete(n);
    if (r <= 0)
      return r < 0 ? 1 + n : 0;
  }
  return 0;
}
bool short_term(int s, int &k) {
  if (--k < 0)
    return false;
  auto &v = nodes[s];
  if (v.kind == L)
    return short_term(v.left, k);
  if (v.kind == A)
    return short_term(v.left, k) && short_term(v.right, k);
  return true;
}
bool fits(int s, int k) { return short_term(s, k); }
int main(int argc, char **argv) {
  init();
  for (int i = 0; i <= 7; i++) {
    nodes[50 + i] = {L, 60 + i};
    nodes[60 + i] = {L, 70 + i};
    nodes[70 + i] = i ? Node{A, 82, 69 + i} : Node{0};
  }
  nodes[83] = {L, 70};
  nodes[80] = {F};
  nodes[81] = {X};
  nodes[82] = {1};
  if (argc != 4)
    return 1;
  int n = atoi(argv[1]);
  Rank a = strtoull(argv[2], nullptr, 10), b = strtoull(argv[3], nullptr, 10);
  if (n < 4 || n > 44 || a > b || b > grammar[n][0].count)
    return 2;
  bool check_flow = getenv("FLOW");
  bool terms = getenv("REDUCT");
  bool second = getenv("REFINE");
  bool show = getenv("SHOW_TERMS");
  for (Rank r = a; r < b; r++) {
    if (second) {
      int code = getchar();
      if (code == EOF)
        return 4;
      if (code) {
        if (!terms)
          putchar(code);
        continue;
      }
      build(0, n, 0, r, false);
      if (check_flow) {
        for (int i = 0; i <= 7; i++) {
          int r = concrete(i);
          if (r == 0 && flow::rejects(i)) {
            code = 19 + i;
            break;
          }
          if (r == 0 || i >= 2)
            break;
        }
        putchar(code);
        continue;
      }
      if (terms) {
        int s = 0;
        top = 100;
        visits = 2000;
        try {
          for (int i = 0; i < 12; i++) {
            changed = false;
            int t = reduce_once(s);
            if (!changed || !fits(t, 80))
              break;
            s = t;
          }
        } catch (Limit &) {
        }
        printf("%llu ", (unsigned long long)r);
        encode(s);
        putchar('\n');
      } else
        putchar(refine());
      continue;
    }
    build(0, n, 0, r, r != a);
    if (show) {
      encode(0);
      putchar(' ');
      printf("%d\n", classify());
    } else
      putchar(classify());
  }
  return ferror(stdout) ? 3 : 0;
}
