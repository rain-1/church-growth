// Necessary condition for F C_n f z to reduce to a word f^k z.
// 0-CFA with one address per lambda site. Iterate to a checked fixed point.
namespace flow {
using Bits = uint64_t;
constexpr Bits letter = Bits(1) << 62, word = Bits(1) << 63;
Bits arg[64], body[64];
int scope[48];
bool grew;

void add(Bits &a, Bits b) {
  if (b & ~a) {
    grew = true;
    a |= b;
  }
}
Bits apply(Bits g, Bits x) {
  Bits out = (g & letter) && (x & word) ? word : 0;
  for (g &= letter - 1; g; g &= g - 1) {
    int i = __builtin_ctzll(g);
    add(arg[i], x);
    out |= body[i];
  }
  return out;
}
Bits visit(int s, int d) {
  auto &v = nodes[s];
  if (v.kind == A) {
    Bits a = visit(v.left, d), b = visit(v.right, d);
    return apply(a, b);
  }
  if (v.kind == L) {
    scope[d] = s;
    add(body[s], visit(v.left, d + 1));
    return Bits(1) << s;
  }
  return arg[scope[d - v.kind - 1]];
}
bool rejects(int n) {
  fill_n(arg, 64, 0);
  fill_n(body, 64, 0);
  // Sites 44 and 45 stand for the two input binders.
  for (int k = 0; k < 80; k++) {
    grew = false;
    add(body[44], Bits(1) << 45);
    Bits y = arg[45];
    for (int i = 0; i < n; i++)
      y = apply(arg[44], y);
    add(body[45], y);
    Bits result = apply(apply(apply(visit(0, 0), Bits(1) << 44), letter), word);
    if (result & word)
      return false;
    if (!grew)
      return true;
  }
  return false;
}
} // namespace flow
