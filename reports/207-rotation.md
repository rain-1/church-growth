# A rotation whose circumference is an enormous numeral

Case 122 at 40 bits fails the strict Church test on input six. This is
a proof by full β-reduction. The counterexample normalizes. We do not
claim six is the least failing input.

```
P = λn.(λx.x x) (λa.a (λb c.a c b) n)

M = C_6
θ_x a b = x b a
G x = x θ_x M
```

Write `U^[q]` for `q` copies under composition. Throughout, numerical
means a Church numeral of **even index at least six**. Composition
powers used as terms stand for `λz.U(...(U z))`. We may identify one
copy with the original when it reduces to an abstraction, by β alone.

## The route

For each even integer `c ≥ 6` start a new ladder

```
Y_0 = M
Y_(i+1) z = z^[c] Y_i.
```

The identity `G C_c = θ_(C_c)^[c] M = Y_c` follows immediately. We prove

```
G Y_c                = Y_(c−2)^[p]      for some even p ≥ 6^c
G (Y_(c−2)^[p])      = C_d              for some even d ≥ 6.
```

The rotation in the first equation has `c/2` positions. Its length
expands with the *value* of an intermediate output.

To see why these suffice, write `H = θ_(θ_G)`, so `H a b = G a b`.
Expanding the self-application gives

```
P M = G G = G θ_G M = θ_G H M M = G M H M = H^[6] Y_5 M,
```

where the initial ladder uses `c = 6`. The finite calculation below gives
`G Y_5 = Y_3^[r]` and `G (Y_3^[r]) = C_c` for even `c ≥ 6`. The next
three applications of `G` give `Y_c`, `Y_(c−2)^[p]` and `C_d`, and the
sixth gives `Y_d` on the new ladder with parameter `d`. All six outputs
reduce to abstractions. Thus `H a = λb.G a b` reduces to the same result
as `G a` at each stage. No general η rule is needed.

The output `Y_d M` is `Y_(d−1)^[6^d]`. It has exactly **one** leading
binder in full β-normal form. With a fresh variable `z`, one copy gives
`z^[d] Y_(d−2)`, a neutral headed by `z`. Each further copy substitutes
another such neutral as the iterator, keeping the head variable and a
nonempty list of arguments. The closed ladder entries in the arguments
have normal forms by induction on height. A literal Church numeral has
two leading binders.

## Application on a ladder

Call every numerical term level zero. For `j > 0` level `j` comprises
all positive powers `Y_j^[q]`. These are labels for admissible
representations. We use the following transitions on levels up to `c`,
where `f_i` denotes application of one copy of `Y_i`, `i ≥ 1`.

```
f_i(0) = i−1
f_i(j) = j−1   if j > 0 and either i = 2 or (i ≥ 2 and i,j have equal parity)
       = 0     otherwise, for j > 0.
```

When the output has positive level the exponent is even and at least
`6^c`. Indeed, applying `Y_i` to `C_a` gives `C_a^[c] Y_(i−1)`.
For `i > 1` this is a power with exponent `a^c`. At `i = 1` the result
is numerical. For positive argument level `j` we use

```
Y_i (Y_j^[q]) = Y_j^[cq] Y_(i−1).
```

Here is a full induction for the table. At maximum index `m` first
handle `i=m, j<m`, then `j=m, i≤m`. The iteration on the right starts
below `m` and remains below by the earlier entries. In the first pass
all its operators are below `m`, and in the second pass all needed
entries of row `m` are now available. Hence the positive exponent bound
also passes to the final step.

* Row `j=1` sends everything to zero. Row `j=2` counts down by ones,
  then alternates `0,1`. Because `cq ≥ c ≥ i` and `cq` is even, starting
  at `i−1` gives one exactly when `i` is even.
* For `j ≥ 3` the orbit from zero alternates `0,j−1`. Thus `i=1` gives
  zero after an even number of steps. For `i=2` the first step reaches
  zero, leaving an odd number of steps. For `i≥3` with `i,j` of the same
  parity the same thing happens. With opposite parity the first step
  gives `i−2` and the second zero.

This is the claimed table including the exceptional second row.

## The first turn

Put `V=Y_c`, `B=Y_(c−1)` and `A=Y_(c−2)`. Write

```
D_0 = B
D_i = θ_V D_(i−1)
D_i z = V z D_(i−1)        (i ≥ 1).
```

Restrict arguments to the even levels `0,2,…,c−2`. On these levels,
every odd `D_i` sends everything to zero. Every strictly positive even
`D_i` rotates by subtracting two modulo `c`.

Indeed, on level `j` the table gives `V z = Y_k^[u]` where `k=j−1`
for `j>0` and `k=c−1` at zero, with `u` even and at least `6^c`.
Thus `D_i z = Y_k^[u] D_(i−1)`, with `k` odd.

* At `i=1` this starts from `B`. For `k=1` it immediately reaches zero.
  Otherwise it reaches level `c−2` and then zero. Each further pair
  from zero returns to zero.
* For odd `i>1` the first copy gives `D_(i−1)^[c] Y_(k−1)`. The
  induction hypothesis rotates around `c/2` positions exactly twice,
  returning to level `k−1`. The second copy sends this to zero, also
  for `k=1`. Further pairs preserve zero.
* For positive even `i` that same first copy gives a numerical term by
  the odd case. The remaining odd number of copies ends at level `k−1`,
  as required.

Now `G V = D_c M` is at level `c−2`. Its final application of `Y_(c−1)`
to a numeral guarantees the exponent bound on `p`.

## The second turn

Reset `V=Y_(c−2)`, `B=Y_(c−3)`, `A=Y_(c−4)` and let `X=V^[p]`.
Define `E_0=B`, `E_i=θ_X E_(i−1)`, so `E_i z = X z E_(i−1)`.
In this section a star denotes an arbitrary **positive power** of the
named term, `N` any numerical term. Each occurrence may choose a new
representative.

The table gives `V N → B*`, `V B* → N`. Since
`c−2 ≥ 4`, `V A*` has odd level `c−5`, which
`V` sends to zero next. Consequently

```
X N → N,        X A* → N,      X B* → B*.
B N → A*,       B A* → N,      B B* → A*.
```

For `1 ≤ i ≤ c` the key is the following simultaneous descent.

```
                        i odd        i even
E_i N or E_i A*         E_(i−1)*     E_(i−1)*
E_i B*                  N            A*
E_i E_(i−1)*            N            E_(i−1)*
B E_i*                  N            E_(i−1)*
V E_i*                  E_(i−1)*     E_(i−1)*
```

Induct on `i`. For a numerical input or `A*`, `X` yields a numeral,
which multiplies the copies of `E_(i−1)`. For input `B*` we must compute
`B^[u] E_(i−1)` for an even `u ≥ 2`, by the table for `V`. If `i=1`,
pairs of `B` on `B` give zero level. For larger odd `i` the previous
two entries for application of `B` give `E_(i−2)*` then `N`. For even
`i` the first gives `N`, and the remaining odd number gives `A*`.

For the third row, `X E_(i−1)*` descends in `i−1` steps of `V` to
`B*` by induction. Since `p ≥ c+2` is even, it ends at `B*` with
even exponent when `i` is odd, and at `N` when `i` is even. Applying
to `E_(i−1)` now gives the claimed row by the same calculation.

Finally `B E_i^[q] = E_i^[cq] A` and `V E_i^[q] = E_i^[cq] B`.
From `A` the odd case alternates `E_(i−1)*, N`, and the even case
stays at `E_(i−1)*` from the first step. From `B` the first step
is `N` or `A*` respectively, and the second is `E_(i−1)*` in both
cases. This proves the last two rows.

Thus `G X = V^[p−1] E_c M`. The first `c` copies descend to `B*`.
There are an odd number left, so the result before the final `M` is
numerical. Application to `M` preserves numericality.

## The finite entry calculation

`strict40special.six_start` checks just the two initial applications of
`G` on the six-ladder. Its values are numerals, powers of ladder entries,
`θ_x`, and powers of `λz.x z y`. It uses direct application equations
for each constructor. The only counts are exact `1`, exact `6`, and a
positive multiple of `36`. This last class is closed under multiplying
by any count, and applying one represented numeral to another always
has index divisible by `36`. For iteration by an unknown multiple of
`36` the checker demands a repeated abstract state, preperiod at most
`36` and period dividing `36`. Then every such iterate lands in the
same abstract state. The concrete exponents need never repeat.

Run `python3 -m unittest -v test_strict40special` to replay that entry
calculation and verify the source match. The two unbounded turns above
are mathematical inductions external to the finite replay.
