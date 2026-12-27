# 304. Two 33-bit programs with a single numerical answer each

The two erasing self-applications from [note 286](286-reject.md) were still [unranked at 34 bits](293-total.md). One scores only at input one. The other scores only at four. We can now give the full domain of each program, including the distinction between divergence and a normal form of the wrong shape.

Use $M=C_n=\lambda f x.f^{[n]}x$, $K x y=x$ and function composition powers in brackets. Both programs are $(\lambda u.u\,u)T$. Supply M and fully β-normalize, without η. Only a literal $C_k$ scores k. Divergence in the following table always means **failure to reach even a weak head normal form**.

| Program | BLC | $T t a$ | Sole hit | Divergence |
|---|---|---|---|---|
| Thread | `010001101000000101110011011000110` | $t(a t)(K a)$ | $C_1$ at one | Six, and every $n\ge8$ except $1\bmod 6$ |
| Double | `010001101000000101011101011000110` | $t\,a\,t(K a)$ | $C_4$ at four | $n\ge7$ congruent to 1 or 2 modulo six |

At all other inputs they normalize and miss. The running maximum starts at $-1$ and stays there up to the sole hit, after which it is constant.

## Two clocks, two proof problems

In each case set $X_0=M$, $X_{i+1}=T X_i$. The original programs on M reduce respectively to

$$
X_n(K^2 M),\qquad X_n(K T)(K M).
$$

For example the second reduces to $T\,M\,T(K M)=M\,T\,M(K T)(K M)$. We split the height of the tower from the index inside M. Fix n temporarily and allow an arbitrary height i. The equations for each new level are

$$
\begin{aligned}
\text{Thread: }\quad X_{i+1}z &= X_i(z X_i)(K z),\\
\text{Double: }\quad X_{i+1}z &= X_i z X_i(K z).
\end{aligned}
$$

The first proof problem is to calculate with n as an **unknown integer in a progression**. The second is to find an induction step that controls arbitrarily many levels i. These problems need quite different tools. In particular there is an unexpected triangular region of values for Double just outside the original argument.

## A triangular law for Double

Write $V_{i,j}=X_i(K^j T)$, using j ignored binders. For every $n\ge1$ and $j\ge2$ set $h=\lfloor j/2\rfloor$. Then

$$
V_{i,j}=
\begin{cases}
 K^{j-2i}T & 0\le i\le h,\\
 T(K^{2h+2}T)& i=h+1,\\
 K^{4h+2-2i}T& h+2\le i\le 2h+1,\\
 K^2 T& i\ge2h+2 \text{ even},\\
 T& i\ge2h+2 \text{ odd}.
\end{cases}
$$

In fact the whole table is independent of the positive numeral used as seed. To prove this use $V_{0,j}=K^j T$, since a positive numeral fixes constant functions. The next level applies the old value first to $X_i$ and then to $K^{j+1}T$. Three cases do almost everything.

* With at least two wrappers, lose two.
* With exactly one wrapper, obtain $T(K^{j+1}T)$.
* With no wrappers, obtain $T X_i(K^{j+1}T)=V_{i+1,j+1}$. This moves **one column right in the new row**.

The exceptional value $T(K^l T)$ for $l\ge4$ loses four wrappers in the next level. Indeed $T(K^l T)X_i(K^{j+1}T)$ gives $K^l T$ applied to $X_i$, $K^l T$, $K X_i$, $K^{j+1}T$.

Induct on the row, checking the formula from large j downwards. This is finite since $j\ge2(i+1)$ in the new row is immediate by removing two wrappers. The only rightward dependencies occur when the old value is T. At $i=h$ and $j=2h$ the next column has old value $K T$, giving exactly the exceptional value in both columns. At $i=2h+1$ the new row at $j+1$ gives $K^2 T$, including when $j+1=2h+2$ falls in the next pair of columns. Later odd i with value T use the same return to $K^2 T$. This proves the formula.

Now consider the column **j = 1** of interest. A T entry there at an odd height $i\ge3$ forces $V_{i+1,1}=V_{i+1,2}=K^2T$. An entry $K^2 T$ at an even height gives T next. Once either one appears at the prescribed parity we have the answer for every higher level. If a level instead diverges, every subsequent level demands it in operator position.

In the original program the final operand is $K M$. The alternating pair becomes $K T$ and $T(K M)=K M$, respectively. For the latter, $T(K M)z=M(K M)(K z)=M$, so the unused binder around M is essential. Both normalize and miss.

## The stable row for Thread

In this section T has the Thread body. At $n\equiv1\bmod6$ with $n\ge7$, the finite prover below checks $X_1 M=K M$ and the following four equations for $i=2$.

$$
 X_i M=K M,\qquad X_i(K M)=M,\qquad X_i X_{i-1}=M,\qquad X_i X_i=M .
$$

Suppose these hold at $i\ge2$ and $X_{i-1}M=K M$. Immediately
$$
X_{i+1}(K M)=X_i M(K^2 M)=M,\qquad
X_{i+1} X_i=X_i(X_i X_i)(K X_i)=M .
$$
Substituting the second identity gives $X_{i+1} X_{i+1}=M$. Finally $X_i^{[n]}X_{i-1}=M$ because the first step yields M and the remaining even count alternates between M and $K M$. Thus, writing $P=M X_i$,
$$
 X_i P=X_{i-1}(P X_{i-1})(K P)=X_{i-1} M(K P)=M,\qquad
 X_{i+1} M=(X_i P)(K M)=K M.
$$
This closes the induction. Every height $h\ge4$ gives $X_h(K^2 M)=X_{h-2} M(K^2 M)(K^3 M)=K^3 M$.

## How to reach a divergent pair

At positive n all positive levels demand their argument at weak head. At level one the two equations give $(z M)^{[n]}(K z)$ and $z^{[n]} M(K z)$. Both force z. The inductive step uses strictness of the preceding level on $z X_i$ or directly on z.

For Thread, height $h\ge6$ on $K^2 M$ demands $X_{h-2} M$. Write $j=h-3$. This in turn demands $X_j(M X_j)$, hence $(M X_j) X_{j-1}=X_j^{[n]} X_{j-1}$, hence the pair $X_j X_{j-1}$. The pair demands $X_{j-1} X_{j-1}$ by expansion. This square demands $X_{j-1}X_{j-2}$ for $j>3$. A single divergent predecessor pair at index i consequently settles **all heights at least $i+3$**. The hardest residue in this search needs i equal to seven.

## Symbolic powers with an unknown count

[period37.py](../period37.py) extends the [finite power evaluator](../reject33.py). In a run with floor b and modulus d the index n may be any $b+dk$ for $k\ge0$. Use $b=7,\ldots,12$ and $d=6$. The tags and their obligations are as follows.

* M is the input numeral, T the chosen constructor, and $+$ an arbitrary positive numeral. Numerals applied to numerals exponentiate and may forget the result to $+$. Any positive numeral on a constant function returns that constant. The unknown numeral has no other action.
* $K u$ and $T u$ are explicit closures. A constant ignores its operand. A T closure on z computes one of the two equations above with u replacing the preceding level. The triangular formula may shortcut a Double call on a recognized tower and $K^j T$, $j\ge2$.
* A power tag $(u,l)$ denotes a composition power of u with some positive count at least l congruent to l modulo d. M acting on an operand can start a power with $l=b$. Acting on a prior power multiplies the lower bounds, since multiplying the actual counts also multiplies residues. These representations can all be obtained by forward β reduction, using fresh binders for composed functions.

To apply a power, produce operand tags $z_0,z_1,\ldots$ by applying u once at a time. If $z_j=z_i$ with $i<j\le l$ and $j-i$ divides d, return the tag at $i+((l-i)\bmod(j-i))$. Each step was proved on all realizations of the tag, so this is valid even if the actual terms at i and j have different numerical indices. The period condition makes the same tag valid at every admissible count. Without a verified recurrence the rule refuses. It never uses an extra iteration beyond the guaranteed prefix to justify a divergence.

Memoize only completed finite applications. Re-entering a pending pair proposes a divergence proof. The return must pass the demand checks at every enclosing call, including those outside the loop.

* An operator is always demanded. In Thread computing $z u$ in the operand of u is justified when u is a strict positive level, or when u is M because the iterator has its seed and positive count. An unsupported operand demand aborts the proof.
* Inside a symbolic power the remaining copies may be nonempty even at the last guaranteed step. Require u to be a strict positive level. In an exact power one may also allow a loop in its known last step.
* Each edge on the cycle spends a genuine head contraction, then reaches its demanded child by forward reductions. The [head-length lemma](250-escape.md) shows that a terminating parent would give a terminating child at strictly smaller cost. The edge works on every realization of the parent tag. Following the cycle indefinitely is impossible with finite head cost.

This validates both finite rule answers and the divergence returns. A budget stop has no mathematical meaning. For example, in the $4\bmod6$ Thread calculation write A, B, C for levels one to three. The discovered loop is
$$
 A(K C)\succ C^{[n]}(K^2 C)\succ C(K^2 C)\succ
 C(K^3 C)\succ B(K^2 C)\succ A(K C).
$$
Here $\succ$ denotes strict demand after the verified intermediate reductions. This cycle is reached from $X_7 X_6$ and is invisible to a search restricted to the first three predecessor pairs.

## The complete finite bases

For each residue the checker searches for a divergent pair at levels three through seven for Thread, or an entry to alternation or divergence at heights three through nine for Double. For the remaining Thread residue it checks the four simultaneous invariants and the preceding M case. The heights below are the first heights **certified by these inductions**. They need not be minimal. The last columns count memoized nontrivial applications in the successful base calculation and edges around a demanded cycle, with zero for a finite answer.

| $n\bmod6$ | Thread from height | Cells / edges | Double from height | Cells / edges |
|---:|---|---:|---|---:|
| 0 | Diverges from 6 | 9 / 3 | Alternates from 5 | 43 / 0 |
| 1 | $K^3 M$ from 4 | 10 / 0 | Diverges from 5 | 63 / 5 |
| 2 | Diverges from 9 | 30 / 3 | Diverges from 4 | 44 / 5 |
| 3 | Diverges from 6 | 9 / 3 | Alternates from 9 | 158 / 0 |
| 4 | Diverges from 10 | 36 / 5 | Alternates from 5 | 87 / 0 |
| 5 | Diverges from 9 | 30 / 3 | Alternates from 5 | 52 / 0 |

For completeness, here are the original programs up to input nine. A dash means weak-head divergence. T in the last column denotes Double's constructor. At zero the reductions are immediate with $C_0$. At one through six use exact counts. At seven through nine use the symbolic engine at the actual height, which also handles the Thread exception at eight.

| n | Thread | Double |
|---:|---|---|
| 0 | $I$ | $K M$ |
| 1 | $M$ | $T(K^2 M)=K$ |
| 2 | $K M$ | $T$ |
| 3 | $K^3 M$ | $T(K^2 M)=K$ |
| 4 | $K^3 M$ | $M$ |
| 5 | $K^3 M$ | $T(K M)=K M$ |
| 6 | — | $K T$ |
| 7 | $K^3 M$ | — |
| 8 | — | — |
| 9 | — | $T(K M)=K M$ |

All the finite outputs shown normalize. The body of T has a rigid head with multiple operands. The unused binders of K and the displayed wrapped values give the other misses, with $K M$ having a third binder. No η steps or inference from timeouts are involved.

## Reuse and replay

The recognizer `bound(f)` accepts the original programs, their direct self-applications $T T$, or either form supplied to a pure application tree of the input under the input binder. It also accepts explicit towers with independent height and seed. The seed can be any such tree. The height is a product of the indices of any nonempty list of such trees, applied as nested iterators to T. For Thread supply $K^2$ of the same seed. For Double supply $K T$ with an optional further operand $K Q$ for any input tree Q. All these forms have no numerical hit from ten onward. In the last form $T(K Q)=K Q$ by the same positive numeral calculation.

Indeed every tree has index at least n on this tail, and so does the height. To get the exact tail profile for each input residue, the parity of the tree index is that of n. Modulo three a multiple of three or a one is preserved by exponentiation. A minus one is preserved for odd exponent and becomes one for even exponent. Thus a non-leaf tree preserves every residue modulo six except two, which becomes four. The argument applies by induction to both children. The verdicts of the base table depend only on this seed residue once the height reaches ten. The function `profile(f)` returns the six outcomes starting with residue zero. Its failure to match a different constructor gives no verdict.

```sh
python3 period37.py
python3 -m unittest test_period37
```

The replay computes all residue proofs anew. The tests compare the triangular law with the earlier exact evaluator and exercise refusals for an inadequate prefix or modulus. The unbounded inductions and soundness arguments are by hand.
