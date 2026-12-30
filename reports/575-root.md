# 575. The exact weak-head domain of the 75-bit tree

[Full normalization is also settled in 579](579-stream.md) · [Executable checks](../root575.py)

[Report 573](573-vertex.md) showed that a computably chosen **vertex** of
the following tree returns any prescribed closed lambda program. Can the
root do the same, perhaps on a completely different set of inputs?

**No.** In fact the root never returns `λx.x x` up to beta conversion.
We can classify every input at weak head. The unexpectedly difficult
part is the multiples of five, where the computation can skip half the
height of the tree to demand a distant sibling.

```text
000101011000000101110010110000000010111101001110100000110011100001101101010

V = λn.n G n n
G = λg x.g (x S K) (g (λa.a x))
```

Here `S x y z = x z (y z)`, `K x y = x`, `I x = x`, `Z x y = y`,
`M x y = x y x`, and `D x a = a x`. Input N is the Church numeral for n.
We use call by name and stop at the first lambda. A claim of two leading
lambdas means there is a beta reduct beginning with two lambdas. We make
no general claim of full normalization in that case.

| n | Result for V N |
|---|---|
| 0, 1 | I |
| 2 | Church numeral for a tower of twos of height `3u−1`, with u itself a tower of height 5 |
| 3 | One leading lambda with its variable applied to five arguments |
| 4 | At least two leading lambdas |
| 5, 6, 7, 8 | Weak-head divergence |
| ≥9, congruent to 4 modulo 5 | `λu v.v Z … Z`, n copies of Z |
| 10 | Weak-head divergence |
| ≥11, congruent to 1, 2 or 3 modulo 5 | Weak-head divergence |
| ≥15, congruent to 0 or 5 modulo 20 | Weak-head divergence |
| ≥30, congruent to 10 modulo 20 | `λu v.v Z … Z`, n copies of Z |
| ≥15, congruent to 15 modulo 20 | At least two leading lambdas |

The witness follows by confluence. A one-binder variable head with exactly
one argument is incompatible with all the displayed outcomes. Thus even
allowing a computable change of the numerical input cannot internalize
vertex selection for V itself.

## A reusable divergence test

Take applicative terms built from S and any unary operators
`U x = x a₁ … aₖ` with k ≥ 1 and fixed operands in the same language.
We require finite definitions with ordinary closed lambda expansions.
Alternatively also admit M, requiring k ≥ 2 for every U in this version.

**Three large operands lemma.** If X, Y, Z' each have at least two
arguments on their syntactic left spine, then `X Y Z'` diverges at weak
head. No assumption on their normalizability is required.

The proof is a finite pushdown calculation. A stack is a word including
the current head as its first letter. Each letter summarizes an
arbitrary term, with the following guarantees.

| Letter | Guarantee |
|---|---|
| 0 | Any term in the language |
| 1 | At least one left-spine argument |
| 2 | At least two left-spine arguments |
| 3 | Either 2, or one argument which itself satisfies 2 |

Before using the rest of the stack, expose the head term to an
unsaturated primitive. This is just weak-head evaluation on that term
in isolation. If it never finishes, neither can the full stack.
Each saturated contraction outputs at least two arguments, except
for a unary operator with k = 1, which preserves the argument count.
In the latter case contracting `U X` when X has rank 2 also preserves
rank 2. Thus a rank-3 input `U X` with X of rank 2 becomes rank 2.
Consequently the possible exposures of a letter, writing operands by
their guaranteed letters, are contained in

```text
0   S | S 0 | S 0 0 | U | M | M 0
1       S 0 | S 0 0         | M 0
2             S 0 0
3       S 2 | S 0 0         | M 2
```

Omit M entries in the first version. For `b c` take letter
`app(b,c) = 2` if b is nonzero, 3 if b is zero and c is 2,
and 1 otherwise. For each possible exposure consume enough additional
letters to saturate it and write the result in front of the untouched
suffix.

```text
S a b c  →  a c app(b,c)
M a b    →  a b a
U a      →  a 0^k
```

To reproduce the finite check, use a nondeterministic word automaton
whose start state is the empty word. For each of these abstract rules
`l → r` on **letters**, include the path spelling all proper prefixes
of l, naming each state by that prefix. All these states accept, since
a short stack might halt. Then repeatedly add an edge from the prefix
of l missing its last letter, on that last letter, to every state
reachable by reading r from the start. The unary case uses ordinary
reachability on zero edges after the mandatory zeros. This computes a
finite fixed point even for unbounded k. If a successor is accepted,
its predecessor is accepted by construction, including any common
suffix. Every actually terminating stack must therefore be accepted.

[The executable proof](../root575.py), function `saturate`, checks that
there is **no** path spelling `2 2 2` in either version. This is stronger
than a search with a bound on execution depth. The distinction between
letters 1 and 3 remembers that a large operand survives inside the
newly formed application.

## Reading the first few leaves

Use `f^[k] x` for iteration and `t a^k` for k trailing copies of a.
Write `a_k` for a left-associated string of k copies of a. Put
`L x = x S K`. The expanded tree has height n and leaves
`N x_i`, where the n-bit path for i acts on N by L on zero and D
on one. The identity `L² N = I` holds for n ≥ 7. Indeed, evaluating
`(S^[n] K) S K` gives the recurrence starting S, K with each next
term the application of the preceding two, reaching I, I at indices
7 and 8. L cycles through `I,Z,K,S,M,I`. Direct reduction now gives

```text
n mod 5       x₀     x₁       x₂       x₃
1              M      D S      I        D(D K)
2              I      D M      M        D(D S)
3              Z      –        A        D(D M)
4              K      D Z      –        –
0              S      D K      K        D(D Z)

A x = x (K x) x
```

Dashes are immaterial. A divergent leftmost subtree remains divergent
with more arguments.

**Residue 4.** The n erasers in `N K (N (D Z))` receive n−1 remaining
siblings. One eraser remains, then the operator appending n Zs, as in
[573](573-vertex.md).

**Residue 3.** `N Z` discards its argument and returns I. The first
four leaves give `A^[n] W`, with `W x = x d^n`, `d = D M`. Already
`A W = W (K W) W → W d^(n−1) W` exposes at least three copies of d.
Now `d d → M M` and `M M d → M d M → d M d → M M d`.
Every outer A demands its argument.

**Residue 1.** Put `U x = x S^n`, `e = D K` and `V' x = x e^n`.
Expanding `M^[n] U V'` gives

```text
U V' U (M U) … (M^[n−1] U)
→ S e^n S^(n−1) U (M U) …
```

After `S e e e → K`, further e's cycle K, K e, e, K K.
The trailing S's therefore leave `S_j U (M U)` with j ≥ n−4 ≥ 3.
We use the elementary string identity

```text
S_j x y → x y (S_(j−2) x y)     (j ≥ 3).
```

It follows by induction from the S rule. Thus the prefix reaches
`U (M U) … → M U S^n … → U S U S^(n−1) …`, exposing
`S_(n+1) U S S`. With m = n+1 and i ≥ 3, the same identity gives

```text
S_i U S S → U S (S_(i−2) U S) S
          → S_m (S_(i−2) U S) S
          → S_(i−2) U S S (S_(m−2) (S_(i−2) U S) S).
```

Two passes leave a large head followed by two large arguments.
Only S and U occur in this prefix. Apply the lemma.

**Residue 2.** Let `d = D S`, `W x = x d^n`, and `Y = M W`, so
`Y x = x d^n W`. The first four leaves give
`M^[n] W M^n → M d^n W Y … → d_(n+1) W Y …`. By induction using
`d d → S S` one gets

```text
d_i x y → x y (d_(i−2) x y)    (i odd, i ≥ 3)
d_i x   → x S (d_(i−2) x)      (i even, i ≥ 4).
```

For n odd, `S d^n → S S d_(n−1)` by the same two-copy recurrence.
Hence `d_i W Y` for even i ≥ 4 becomes
`d_(i−2) W Y (d_(n−1) (d_(i−2) W) Y)`. Two passes suffice.
For n even, `d_(n+1) W Y` reaches
`W Y … → Y d^n … → d_(n+1) W d^(n−1) …`.
For odd i ≥ 3 use

```text
d_i W d d → W d (d_(i−2) W d) d
          → d_(n+1) (d_(i−2) W d) d
          → d_(i−2) W d d (d_(n−1) (d_(i−2) W d) d).
```

Again two passes yield the three large terms, now over S and unary
operators d, W, Y.

## Multiples of five and the distant sibling

Let n ≥ 10. Write `G_j` for the right sibling of height j on the left
spine, covering leaves `2^j` through `2^(j+1)−1`. Its initial seed is
`D (L^[n−j−1] N)`. Introduce

```text
B a b c = a (b c)       P x = x (K x)       T x = x I (K x)
J = D Z                 H = D(D I)
R x = x J^n             W x = x H^n          U x = x K^n
E_i = K^[i] R           C = G₂
```

Leaves 4 through 7 start with `B, D P, T, D H`. Therefore

```text
C y₁ … yₙ → (T^[n] W) y₁ … yₙ P^n.
```

This follows from `(B^[n] f) t y₁ … yₙ → f (t y₁ … yₙ)`.
Both `H H` and `J J` reduce to I. Thus
`T W → H_n (K W)`, giving W for odd n and K W for even n.
For even n, `T (K W) → W (K (K W)) → H_(2n−2) → I`.
Further T steps cycle `I, K I, K (K I)`.

One sibling is an immediate trap. Leaves 8 through 11 start with
`Z, –, F, D(D A)`, where `F x = x (K x) x (K x)`.
As in residue 3, with `d = D A`, `F (N (D d))` exposes three
copies of d. Here `d d → A A → A (K A) A →* A (K A) A`.
F is strict, so **G₃ diverges**.

Now put `p = floor(n/2)`. The first eight leaves give
`(S^[n] U) E_n C`. The S recurrence with seeds `a₀ = E_n, a₁ = C`,
`a_(i+2) = a_i a_(i+1)` yields `U a_n a_(n+1)`.
For i ≤ p,

```text
a_(2i)   = E_(n−i)
a_(2i+1) = C E_(n−1) … E_(n−i).
```

### Even n

`a_n K^n a_(n+1) → R K^p a_(n+1) → J K^(p−1) a_(n+1)`.
Since `J K^(p−1) → K_(p−4)`, even p selects G₃ after discarding
`a_(n+1)` and G₄. Odd p selects `a_(n+1)` and discards G₃.

In the latter case C receives p erasers followed by
`G₄ … G_(p+3)` before inserting the n P's. If `T^[n] W = K^[h] I`,
0 ≤ h ≤ 2, the first h erasers disappear and `E_(n−h−1)` consumes
all remaining erasers and the p siblings exactly. This leaves
`R P^n → P J^n P^(n−1) → P`, using `P J → J` and `P P → P`.
Consequently the head is `G_j (K G_j)` for j = p+4, followed by
the remaining siblings.

For n ≥ 30, the seed of G_j is D S and j is 4 modulo 5. Its first
two leaf seeds are K and D Z. The n erasers thus have j−1 arguments
from inside G_j, one from `K G_j` and n−1−j outer siblings.
Exactly one eraser remains, giving `λu v.v Z … Z`.

For n = 10 the seed of G₉ is D N instead. Direct reduction gives
`L³ (D N) = S b₁₁ K`, with `b₀=K, b₁=S, b_(i+2)=b_i b_(i+1)`.
Indeed `L² (D N) = (S^[10] (K S)) K`, so the next S and K give
`K S b₁₀ b₁₁ K`. The next L demands `b₁₁ S`. The finite
[flow checker](../front562.py) certifies its divergence at depth 1
after replacing b₆ by `λx y.S (S y) (x y)` and b₇ by `S (S b₆)`.
All subsequent L steps, then the first leaf iterator, demand it.

### Odd n

Now C gets p erasers, then p+1 copies of K. After inserting the P's
the complete spine starts

```text
W E_(n−1) … E_(n−p) K^(p+1) P^n K^p E_p G₃ G₄ …
```

`W E_(n−1) → R H → H J^n → I` since `H J → I` and `J J → I`.
Then `E_(n−2)` eats p−2 erasers and p+1 K's.
The next block gives `R P^n → P J^n P^(n−1) → J P^(n−1) → P`
since `J P → P Z → I` and `P P → P`. Using
`P K K → K K`, we reach `K_p E_p G₃ G₄ …`.
For even p this again demands G₃. For odd p, E_p consumes
`G₄ … G_(p+3)`, leaving `R G_j → G_j J^n`, j = p+4.

Here j is 1 modulo 5 and G_j starts at D Z. The first two seeds are
K and D Z. After consuming j−1 internal siblings and n−j+1 copies
of J, the remaining operator `N (D Z)` is fed j−1 copies of J.
This reduces to `J Z^n J^(j−2) → J` since n and j are odd.
We reach `G_(j+1) Z` with the remaining siblings.

This next sibling starts at D I. Two L steps give B and `L B = B`.
Thus it begins with `B^[n] (N (D B))`. The number of arguments is
j internal, one Z, and n−j−2 outer, totaling n−1. Since
`B^[n] f` exposes n+1 binders before invoking f, at least two
leading binders survive.

## The exceptional tower at input two

Let N = 2, `d = D N`, `W x = x d d`, and `T' x = x (x (K x))`.
Here the first leaf seed is Z, so the first pair drops out and we get
`T' (T' W)`. Write `t₁=2, t_(i+1)=2^t_i`.
The operator d maps Church m to Church `2^m` by Church exponentiation.
In particular `d d → N N` represents 4.

```text
X = T' W → W (W (K W)) → d d d d d → (Church u) d
u = t₅

T' X → X (X (K X)) → d^[2u] (K X) → d^[2u−1] X
     → d^[2u−2] (X N) → d^[3u−2] N
```

The result is precisely Church `t_(3u−1)`. The calculation is
symbolic. A finite reduction timeout on this input would be misleading.

## Reproduction and limits

Run `python3 root575.py` from the repository root. Besides the stack
proof it checks the leaf identities, small head observations, the finite
flow certificates at 5, 6 and 10, and the sibling calculations on
multiples of five through 130 after compressing the T iteration.
The last range is a regression test. The uniform result rests on the
algebraic argument above. No Lean verification is claimed. [Report 579](579-stream.md) follows
the 15 modulo 20 family under both binders and proves an infinite
stream of lambdas.
