# 427. Seven permutations and a weak-head theorem

Three unresolved 49-bit programs from [the wrapper census](426-wrapper.md) belong to a small family with two readings. Each is a closed Busy Beaver candidate. Each is also a call to a function on Church numerals. **Every such call reaches a lambda, for every input and every word.** Whether reduction finishes under the lambdas is a separate question.

## One source, two readings

Write $w[a,b;c]$ for the right-nested action of a word in a and b on c. For example $baa[a,b;c]=b(a(a\,c))$. Require both letters. Write $f^{[k]}x$ for k iterations and $C_k=\lambda f x.f^{[k]}x$. Expand each definition in place.

~~~text
Δ       = λu.u u
B_w     = λa b c.w[a,b;c]
X_{k,w} = λx.x^[k] B_w
P_{k,w} = Δ X_{k,w}
G_w     = λn.Δ (λx.n x B_w)
~~~

There are three compatible β-contractions from $G_w C_k$ to $P_{k,w}$. Substitute the numeral, contract $C_k\,x$ under the launcher, then apply the result to $B_w$. A lazy evaluator may take a different sequence of steps. Confluence gives identical full-normalization outcomes. Use call by name for weak head, full β-reduction without η for normal forms and unshared BLC syntax bits for size.

If w has i copies of a and j of b, the three lambdas and final c cost eight bits. Each a costs six including the application, each b five. Thus

$$
 |B_w|=8+6i+5j,\qquad
 |P_{k,w}|=20+4k+6i+5j,\qquad |G_w|=31+6i+5j.
$$

We enumerate positive k. At exactly 49 bits, $4k+6i+5j=29$ has only $(k,i,j)=(3,2,1),(2,1,3)$ with all entries positive. The corresponding functions cost 48 and 52 bits respectively. An output need not be a Church numeral.

## Theorem for arbitrary finite application trees

**Claim.** Any finite application tree with leaves $B_w$, even with a different word at each leaf, weak-head normalizes. So do $P_{k,w}$ and $G_w C_k$ for all $k\ge0$.

Use finite, nonempty lists of letters as values. A letter is either $B_w$ or

$$
 D_w(u)=\lambda b c.w[u,b;c]
$$

where u is itself a value. The syntax is inductive, with no cyclic back references. Interpret a singleton as its actual letter. A list of length at least two denotes $\lambda z.f_1(\ldots(f_m\,z)\ldots)$ with fresh z. Every value is syntactically a lambda.

For **one letter** applied to a value v, the following are directed reductions.

* $B_w\,v$ gives $D_w(v)$.
* $D_w(u)\,v$ gives the concatenation obtained by replacing a by u and b by v in w. After the first contraction the result has a final binder. Under it, flatten each occurrence of a multi-letter composition by contracting its application to its operand. Single letters need no expansion. Since w has at least two letters, the concatenation really does have a final binder.

For a **list** applied to v, contract its outer binder if it is composite, then act from right to left. At each step the argument is again a finite value. The number of original letters still to act strictly decreases even if the argument explodes. This proves closure under application. Induction on the finite application tree now suffices.

Finally $\Delta X\to X X\to X^{[k]}B_w$. For each value v, $X v\to v^{[k]}B_w$ reduces to a value by k uses of closure. Apply that fact k times. It also covers zero. A finite reduction to an abstraction implies termination of call-by-name weak-head reduction by head standardization. The Church-input reduction above gives the same conclusion for $G_w C_k$.

**Limit.** Readback introduces rigid variables. When a rigid head consumes v, the full answer needs a normal form of v. The number of unprocessed letters in one call gives no bound on the resulting tree of obligations. [425](425-wall.md) supplies a stronger, directional argument for one example.

## What changes under a permutation?

Here are all seven sources in this slice. Row numbers refer to the 150 wrappers in [426](../results/round49.tsv). A dash in that column means the earlier [wrapper ledger](../results/wrapper49.tsv) had already resolved the case. The last column is a fresh standalone run of Lambweh's full-mode finite-call prover with a 20,000-operation budget. Work counts prover operations.

| k | w | Row | Full answer against Melo in the two ledgers | Finite-call work |
|---:|---|---:|---|---:|
| 3 | aab | 140 | below | — |
| 3 | aba | — | below | 4,907 |
| 3 | baa | 136 | open | — |
| 2 | abbb | 14 | open | — |
| 2 | babb | — | below | 1,224 |
| 2 | bbab | — | below | 10,525 |
| 2 | bbba | 13 | open | — |

[428](428-affine.md) computes the binary orders of all three answers in the last column. A missing proof is inconclusive. Row 140 is a useful positive control for that distinction.

## Larger pilot

[The script](../composition_pilot.py) generates the family and checks its cardinality separately by summing
$\binom{i+j}{i}\max(0,\lfloor(L-20-6i-5j)/4\rfloor)$ over positive i and j for bit limit L. It checks encoding, the Church substitution and uniqueness. It replays every successful finite table using [Lambweh at 02892ad](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7).

* Through 49 bits, 38 of 44 instances have finite tables at this budget. Through 61, 170 of 331 do. The other 161 are misses for this method alone.
* Restrict to words with one singleton letter and at least two copies of the other. The prover succeeds on 41 of 65 interior placements and 22 of 62 endpoint placements.
* Compare proportions **within** each fixed $(k,i,j)$, so neither the input nor the bit cost changes. Interior wins in eight groups, ties in 23 and loses in zero. In all eight strict wins neither endpoint succeeds.

This is descriptive. The test was chosen after seeing the seven cases. The observation measures one algorithm at one budget. It does not imply an ordering of normal-form sizes, intrinsic proof difficulty or termination. We only counted the proposed larger panels in [the research plan](../RESEARCH-PLAN.md).

~~~sh
python3 -BO composition_pilot.py ../lambweh
~~~

Run from the Church Growth root with the pinned Lambweh checkout alongside it. The general theorem is handwritten. No new Lean certification is claimed.
