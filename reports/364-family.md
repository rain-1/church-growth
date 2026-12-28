# 364. One family of Church hydras

Fix integers $d\ge2$ and $c\ge1$. Use positive Church numerals $C_t=\lambda f x.f^{[t]}x$, full β-normalization without η and the literal numeral index as the value. The common operator and its two inputs are

$$
\begin{aligned}
H_{d,c}\,g\,a_{d-1}\cdots a_1\,y
  &= y\,\underbrace{g\,\ldots\,g}_{c}\,a_{d-1}\cdots a_1\,y,\\
A_{d,c}(h,t)&=\text{index of } (H_{d,c}^{[h]}C_t)\,
                         \underbrace{C_t\cdots C_t}_{d}.
\end{aligned}
$$

The meaning of the two integers is especially clear in the [tree machine](319-phase.md). A positive head looks back d edges to find the ancestor to copy. It inserts c links with decremented labels. The ancestor and its preserved branches therefore move by exactly $d+c$ levels. The height h is the starting label. The base t determines how many copies a zero makes.

The canonical one-input program is

$$
 P_{d,c}=\lambda m.m\,H_{d,c}\,\underbrace{m\,\ldots\,m}_{d+1},
 \qquad p_{d,c}(n)=A_{d,c}(n,n).
$$

Every $P_{d,c}$ is a closed BLC program taking a Church numeral as input. On input zero it returns $C_0$ when d is even and the identity when d is odd. This follows by reducing $C_0 H_{d,c}$ to the identity and then consuming the remaining zeros in pairs.

## The family portrait

| Bits | d | c | What this member tells us |
|---:|---:|---:|---|
| 47 | 2 | 2 | [An exact integer cut](314-cut.md) within a much lower hierarchy. |
| 61 | 3 | 2 | [The linear-rescaling theorem](359b-linear.md) and [PA independence](360-pa.md). |
| 68 | 3 | 3 | The three-copy function in [Tromp's BO.lam](https://github.com/tromp/AIT/blob/master/fast_growing_and_conjectures/BO.lam). |
| 75 | 3 | 4 | The fourth copy improves the launch by a full input level. |
| 76 | 4 | 2 | [The first open diagonal of this family](361-j.md). |
| 84 | 4 | 3 | One fewer copy than arguments. The uniform upper bound below applies. |
| 92 | 4 | 4 | Strictly larger than the 68-bit function on every input from two. |
| 92 | 5 | 2 | A second open problem at the same bit budget. |
| 119 | 5 | 5 | The next step of the strict balanced chain. |

[Report 365](365-patcail.md) puts five of Patcail's closed programs in strict order. The [wiki's 94-bit example credited to Patcail](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions) uses the **same operator** as the 68-bit function, with fixed parameters $h=16,t=2$. Our 87-bit example is $A_{3,2}(16,2)$. The application $C_2 C_2 C_2$ supplies the height. The strict 69-bit program of [359a](359a-race.md) instead uses $A_{3,2}(n^2,n)$ with one final numerical argument. This is why it helps to vary the machine, starting height, base and readout separately. The [tree-substitution program also called patcail.lam](https://github.com/tromp/AIT/blob/master/fast_growing_and_conjectures/patcail.lam) is a different construction.

## A strict infinite chain inside a four-input interval

Write $E(x)=F_{B_x}(x)$ for [our Buchholz diagonal](352-branches.md). For $D\ge3$ and $n\ge4D+2$,

$$
 E(n-4)<p_{3,3}(n)<p_{4,4}(n)<\cdots<p_{D,D}(n)<E(n).
$$

For $D=3$ retain just the first term. The strict comparisons between distinct balanced programs hold already at $n\ge2$, starting with $p_{2,2}$. [363](363-dilation.md) proves these by inserting zero spacers with a periodic pattern along edges. [362](362-upper.md) supplies the two outside bounds. Thus increasing d and c together buys a strict advantage at **every** fixed input from two, even though all fixed balanced programs from arity three have the same diagonal calibration up to an additive shift. The maximum D allowed in the displayed interval grows with n. No single finite input puts the entire infinite chain below the displayed ceiling.

These comparisons carry over to positive running maxima. All programs here return index one on $C_1$. For $n\ge2$ the maximum on the smaller side is attained at some $t\ge2$, since the index at two exceeds one. Compare at that same t.

## The PA argument also transfers

Every fixed balanced pair $d=c\ge3$ has a second property in common with the 61-bit function. **Peano arithmetic cannot prove that infinitely many Church inputs have a full normal form.** This includes the strict 92-bit program $(4,4)$.

To see why, suppose PA proved unbounded success. As in [360](360-pa.md), form the PA-provably computable function g which, given N, searches for the first encoded pair of an input $t\ge N+5$ and a successful trace, then decodes the resulting numeral. In the standard numbers $g(N)=p_{d,d}(t)$ for some such t. By [Buchholz and Wainer, Theorem 5](https://epub.ub.uni-muenchen.de/3843/1/3843.pdf#page=18), some fixed row $G_\alpha$ below $\varepsilon_0$ eventually bounds g.

Use the three-copy launch with index $i=t-4$ but request $x=N+1$ on its first call. This is permitted by [354](354-launch.md) since $2\le x\le t^t$ for sufficiently large N. By the same-height comparison of [363](363-dilation.md), [uniform comparison](358-uniform.md) and [convention shift](360a-shift.md), we obtain

$$
g(N)\ge p_{3,3}(t)> F_{B_i}(N+1)>F_{\widehat\alpha}(N+1)=G_\alpha(N)+1.
$$

Here $\widehat\alpha$ denotes the legal notation of $\alpha$. Its cost is fixed, so the second strict comparison holds for all large N. This is a contradiction. The varying t never needs to be bounded from above. As in 360, the metatheorem invokes the published PA result externally. Every particular standard input is still verifiable in PA.

## Five input units cover many different machines

Combining [362](362-upper.md) with the lower bound of [354](354-launch.md) gives, simultaneously,

$$
 \max_{\substack{2\le d\le c,\ 2(d+c+1)\le n\\1\le h,t\le n}}
 A_{d,c}(h,t)
 \ <\ E(n)\ <\ p_{3,2}(n+5)
 \qquad(n\ge10).
$$

Thus even Patcail's **closed** 94-bit example has numeral index strictly below $E(16)$ and hence below $p_{3,2}(21)$. This comparison concerns numeral values. It makes no claim that the 61-bit function with its argument supplied would fit in the same closed bit budget. In the reverse direction $p_{3,2}(n)<E(10n+2)<p_{3,3}(10n+6)$ for $n\ge7$. Both comparisons target exactly the same intermediate numerical request on their two sides. No global monotonicity of E is required.

We have not ordered $(3,2)$ and $(3,3)$ on the very same input. A comparison of their ordinal lower bounds would not settle it.

## A common upper bound for one fewer copy

The remaining total region with multiple copies is $c=d-1$, $d\ge3$. The [all-height proof of 340](340-paths.md) applies, but its original simulation might have to raise a waiting sibling. We can avoid all such raises. Use the **current path field** of 340 as the required price, independently of any surplus paint actually held. Combine it with the chains of [359b](359b-linear.md).

**Theorem.** For $d\ge3$, $c=d-1$, $n\ge2$ and $1\le h,t\le n$,

$$
 A_{d,c}(h,t)<E((d^2+1)n+2).
$$

### Required field

Let $m=d^2+1$ and let a path go up i edges to the least common ancestor and down j. Define

$$
 U(i)=i+d(d-2)\lceil i/d\rceil,\qquad
 F(s)=\max_z\big(m\,\mathrm{label}(z)-U(i)-dj\big).
$$

Here F measures the required paint at a node. The maximum includes s. Represent a raw node s with label b by a chain of at least h physical nodes of paints at least $F(s)$. Its **first b** nodes must additionally carry at least $F(\mathrm{parent}(s))$. All raw children hang from the innermost node. There are $d-2$ dummy chains above the raw root followed by a zero sentinel. Initially every chain has length h and constant paint $mh$. Thus $S=(2d-1)h+1$ physical nodes suffice.

All physical labels stay at most $mh$. At a save remove the active chain. At a repetition expose one zero, propagate the trigger out through its parent's chain with a duplicate trimmed to zero at each stage, and repeat the complete residual chain t times, as in 359b. The path fields cannot increase. Between different copies one goes at least as far up and down as between the corresponding old nodes. The inherited price of every new copy is covered by the old parent price.

### The positive step

On the last d edges write $P_0,\ldots,P_{d-1},a$ for the path to a positive leaf a. Let W be the subtree at $P_0$ with its last child removed. The new chain has links $L_0,\ldots,L_{c-1}$ of raw label $a-1$ followed by a copy of W. Write $F'$ for the new field. Set

$$
 J=\min_{1\le b<d}F(P_b)-1,\qquad
 D_W=\max_{z\in W}(m\,\mathrm{label}(z)-d\,\mathrm{depth}_W(z)),
 \qquad q_r=\max(J,D_W-dr).
$$

Use [Lemmas 1–3 of 340](340-paths.md#the-geometry-of-a-copy), which compare raw paths before any choice of paint. Their precise consequences here are as follows.

* Every surviving old receiver and every receiver in the copy of W needs at most the field at its former position. This includes descendants at every depth.
* $J\ge0$. At each new link $L_{c-r}$, $1\le r\le c$, all contributions other than those from the copied W are strictly below every old intermediate field. The copied contribution is $D_W-dr$. At the first link even this is below all intermediate fields. Thus $F'(L_{c-r})\le q_r$ and $q_c=J$.
* If $q_r>J$, then $r\le d-2$ and the ancestor r edges above $P_0$ already has field at least $q_r$, by looking down into W. A missing ancestor is supplied by a dummy chain. Every chain closer to W pays at least the corresponding, possibly higher, price.

To implement the move, keep the first $a-1$ guard nodes of the old head. Trim its a-th node to a leaf and lower to $J+1$. This is affordable by inheritance from $P_{d-1}$. The retained guards, and the full physical chains for $P_1,\ldots,P_{d-1}$, all exceed J.

Take an ordinary context copy of multiplicity $(c+1)h$. The nearest eligible physical ancestor lies in the chain of $P_0$ or farther out. Every new block starts at J, and the rest of the block on the path is strictly higher. In the last block stop at the innermost position of $P_0$, keeping its waiting children. If that position was the anchor the new J itself carries the children. Trim every other waiting side tree in the copied blocks, leaving the original branches intact.

Allocate chains from the bottom. If $F(P_0)>J$ keep its entire copied chain for W. For every $q_r>J$ retain the entire chain of the ancestor r edges above it for the corresponding link. These form a contiguous suffix, since $q_r$ can only increase towards W. All these full chains occur in the last block, whose anchor is strictly above that suffix. The other new nodes need only J. Give each at least h block heads in order, absorbing surplus unary positions into the last such chain. There are enough heads even before the expensive suffix, since the final block also starts at J. The old $a-1$ guards go at the front of $L_0$.

The required link prices are nondecreasing towards W. The copy of W pays at least $q_1$ because $D_W\le F(P_0)$ and we supplied at least J. Hence all inheritances on the new chain hold. For every retained child of W, inheritance uses $F'$ at the copied root, bounded by the original field there. **No child has to match the actual surplus paint of its new parent.** This removes the old sibling raises.

### Length and readout

Each raw step yields strict physical descent by [359](359-upper.md). The new size is at most $\max(t,dh+1)$ times the old size. Take fresh index $mn+1$ and request $x=mn+2$. Then $2S\le x$ initially since $d^2+1\ge 4d-2$ for $d\ge3$. Also $x\ge22$ and $\max(t,dh+1)\le x$. The homogeneous initial chain has rank cost $2S-1$ as in 359b. All ranks are between $B_1$ inclusive and $B_x$ exclusive. The first call pays the initial size estimate $2S^2+4$, and seven more pay for the chain and the two exponentiations. This is the numerical argument of [362](362-upper.md) and proves the theorem.

## Atlas and replay

[The CSV](../results/hydra-family.csv) lists every canonical $P_{d,c}$ with $d\ge2$, $c\ge1$ through 200 bits. It has 111 rows, with 92 proved total on positive inputs and 19 open. These are **111 canonical diagonals**. The [much larger census](317-census.md) varies the entire application tree. Other clocks, extra arguments and arbitrary BLC functions are outside this table.

The size is $(d^2+19d+28)/2+(d+4)c$ bits. [The generator](../hydra_family.py) constructs and reparses the literal BLC and checks its positive and zero classifications against the existing recognizer. The ray is the reduced pair d/c. The smaller pair is the preceding member at arity at least two on that ray. A lower bound marked "on success" is conditional on termination at the particular input. Every CSV upper and lower inequality is strict. The lower bound for $(3,2)$ starts at seven. Its upper bound from two uses the new argument above. Blank bound fields indicate that this table supplies no comparison with E.

~~~sh
python3 hydra_family.py --bits 200 > /tmp/hydra-family.csv
diff results/hydra-family.csv /tmp/hydra-family.csv
python3 -m unittest test_hydra_family test_buchholz
python3 -O hydra_dilation.py
~~~

[The checks](../test_hydra_family.py) include 3,000 seeded positive moves for the one-fewer-copy argument at arities three through eight. They recompute the raw path field on both sides, check the unchanged and copied branches, and check the prices and lengths supplied by the retained chains. They also cover the occupied-index rank in 362. These are finite checks. The new family proofs are handwritten and have not been formalized in Lean.

The first open totality question here is whether $(4,2)$ ever fails. [361](361-j.md) gives a binary test and [363](363-dilation.md) shows that any failure would propagate to $(6,3),(8,4),\ldots$ at the same height and base. None of these implications decides the first open case.
