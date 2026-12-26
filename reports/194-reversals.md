# One extra level is affordable

For 40-bit case 916, put

```
D x = x x
R x z = z x
F a b = Q(b) a (R b) b
P = D F.
```

Here `Q(b) = b b`. The argument works for every nonempty application tree
whose leaves are `b`. For each `n ≥ 2`, the full β-normal form of `P C_n`
is a literal Church numeral. No η steps are used. The checker verifies `0`
and `1` separately. Case 916 returns `C_0` and `C_1` respectively.

## A height calculation

Start with numerals of index at least two at height zero. Close these words
under positive composition powers `(R v)^[p]` at height `1 + h(v)`.
We may use any such representation. Application of words yields a word of
height at most the maximum, and if the operator has positive height it yields
one strictly below that maximum.

To see this, induct on the maximum `d`. Numerals applied to numerals give
exponentiation, and on blocks they multiply the number of copies. For
positive `d` first apply a block of height `d` to a lower word `y`. A single
copy returns `y v` with both operands below `d`, so repetition stays below.
Now a block of any positive height at most `d` acting on `y` of height `d`
returns `y v` in the first copy. The case just proved lowers the height.
Further copies stay below by the first case or induction.

## Keeping the previous stage separate

Fix `M = C_n`. Write `X_0 = R M` and `X_(i+1) = F X_i`. We claim `X_i`
sends every word of height `h` to a word of height at most `h`. At zero this
is `b M`. For the step, set `w = Q(b)`, of height at most `h`. Consider

```
X_(i+1) b = (w X_i) (R b) b.
```

* For numerical `w`, the first two arguments give an iteration of `X_i`
  on `R b`, hence a word of height at most `h + 1`.
* For `w = (R v)^[p]` the first copy acting on `X_i` gives `X_i v`, of
  height below `h`. Further copies stay at or below `h`. Applying this
  result to `R b` again costs at most one extra level.

The final application to `b` spends that extra level. A numeral on the
left keeps the height of `b`, and a block on the left strictly lowers
the maximum. This completes the induction.

Now `P M = Q(M) F (R M) M = X_k M` where `Q(M) = C_k`, by closure at
height zero. This proves the claim without estimating `k`. The distinction
between a word and an operation preserving the height of words is essential.
The latter need never itself be assigned a word height.

`strict40special.reversal_rank` checks the tree condition. Run
`python3 -m unittest -v test_strict40special` to replay the boundary checks,
archive case and a positive and negative variation of the tree.
