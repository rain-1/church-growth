// Second pass. Arena-allocated beta reduction for open terms and head loops.
struct Limit {};
int top, visits;
int alloc(int t, int a = 0, int b = 0) {
  if (top >= 16000)
    throw Limit{};
  nodes[top] = {t, a, b};
  return top++;
}
int shift_term(int s, int d, int extra) {
  if (!extra)
    return s;
  if (--visits < 0)
    throw Limit{};
  auto [t, l, r, n, k, w] = nodes[s];
  if (t == L)
    return alloc(L, shift_term(l, d + 1, extra));
  if (t == A)
    return alloc(A, shift_term(l, d, extra), shift_term(r, d, extra));
  return t >= d ? alloc(t + extra) : s;
}
int substitute(int s, int d, int arg, bool closed) {
  if (--visits < 0)
    throw Limit{};
  auto [t, l, r, n, k, w] = nodes[s];
  if (t == L)
    return alloc(L, substitute(l, d + 1, arg, closed));
  if (t == A)
    return alloc(A, substitute(l, d, arg, closed),
                 substitute(r, d, arg, closed));
  if (t == d)
    return closed ? arg : shift_term(arg, 0, d);
  return t > d ? alloc(t - 1) : s;
}
bool changed;
int reduce_once(int s) {
  if (--visits < 0)
    throw Limit{};
  auto [t, l, r, n, k, w] = nodes[s];
  if (t == L)
    return alloc(L, reduce_once(l));
  if (t != A)
    return s;
  if (nodes[l].kind == L) {
    changed = true;
    return substitute(nodes[l].left, 0, r, false);
  }
  return alloc(A, reduce_once(l), reduce_once(r));
}

bool same(int s, int b) {
  if (s == b)
    return true;
  if (--visits < 0)
    throw Limit{};
  auto &v = nodes[s], &w = nodes[b];
  return v.kind == w.kind && (v.kind != L || same(v.left, w.left)) &&
         (v.kind != A || (same(v.left, w.left) && same(v.right, w.right)));
}
struct State {
  int head, len, args[96];
};
State traces[64];
bool pump(int root, int n, int extra = 2) {
  top = 100;
  visits = 5000;
  int args[96] = {81, 80, 50 + n};
  int s = root, sp = extra + 1;
  if (extra != 2) {
    args[0] = args[1] = args[2] = 83;
    args[extra] = 50 + n;
  }
  int low[64];
  for (int it = 0; it < 64; it++) {
    while (nodes[s].kind == A) {
      if (sp == 96)
        return false;
      args[sp++] = nodes[s].right;
      s = nodes[s].left;
    }
    if (nodes[s].kind != L || !sp)
      return false;
    for (int i = 0; i < it; i++) {
      auto &u = traces[i];
      if (u.len > sp || !same(u.head, s))
        continue;
      int k = 0;
      while (k < u.len - low[i] &&
             same(u.args[u.len - 1 - k], args[sp - 1 - k]))
        k++;
      if (k == u.len - low[i])
        return true;
    }
    traces[it].head = s;
    traces[it].len = sp;
    copy_n(args, sp, traces[it].args);
    low[it] = sp;
    s = substitute(nodes[s].left, 0, args[--sp], true);
    for (int i = 0; i <= it; i++)
      low[i] = min(low[i], sp);
  }
  return false;
}
int refine() {
  try {
    for (int i = 0; i <= 7; i++) {
      int z = concrete(i);
      if (z < 0)
        return i + 1;
      if (z == 0) {
        for (int depth : {0, 3, 2}) {
          try {
            if (pump(0, i, depth))
              return 11 + i;
          } catch (Limit &) {
          }
        }
        if (i < 2)
          return 0;
        break;
      }
    }
    if (direct(0, true))
      return 10;
    int s = 0;
    top = 100;
    visits = 2000;
    for (int i = 0; i < 12; i++) {
      changed = false;
      s = reduce_once(s);
      if (!changed)
        break;
      if (direct(s, true))
        return 10;
    }
  } catch (Limit &) {
  }
  return 0;
}
