# 345. When a Veblen position is itself an ordinal

The [61-bit hydra](340-paths.md) contains a family of operations indexed by its raw labels. Before discussing the lambda term, we need to specify exactly what gets computed. Here is the ordinal arithmetic used in [the compiler](346-trigger.md) and [the growth bound](347-levels.md).

Use full β-normalization without η and the index of the resulting literal Church numeral. For $x\ge2$ let $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$ and $F_\lambda(x)=F_{\lambda[x]}(x)$. The choice of fundamental sequences matters. All choices specific to this experiment are given below.

## From finite positions to Schütte symbols

A symbol is a finite list of nonzero entries at distinct ordinal positions. Write $V_i(P;b)$ for the value with positive positions P and an additional entry b at zero. Write $p:a$ for an entry a at position p. Missing positions have entry zero. For example $V_0(2:1,1:c;b)$ is the old ternary $\varphi(1,c,b)$.

This is Schütte's Klammersymbol construction. See [Ranzi and Strahm, Definitions 5.8–5.9](https://home.inf.unibe.ch/thomas.strahm/download/pdf/FIT.pdf#page=17) for the construction and the large Veblen ordinal, [Proposition 5.13 and Lemma 5.14](https://home.inf.unibe.ch/thomas.strahm/download/pdf/FIT.pdf#page=18) for comparison and the finite restriction, and [Proposition 5.21](https://home.inf.unibe.ch/thomas.strahm/download/pdf/FIT.pdf#page=20) for the small Veblen ordinal. Our repeated change of base, branch conventions and application to the hydra are specified here.

Start with a normal function f with $f(0)>0$. Normal means strictly increasing and continuous at limits. Write $E_p^a(f)$ for the normal function obtained by filling position $p>0$ with a, leaving the final argument free. Use

$$
d_0(f)=f,\qquad d_p(f)(z)=E_p^z(f)(0).
$$

Take $E_p^0(f)=f$. At positive a, $E_p^a(f)$ enumerates in increasing order from index zero the common fixed points of

$$
d_q(E_p^c(f)),\qquad q<p,\quad c<a.
$$

Apply these operations to the base from the highest occupied position downwards, then evaluate at b. In particular for fixed higher entries and least positive position p, abbreviate the base after those higher entries by G, and put $G_a=E_p^a(G)$. The value of the symbol is $G_a(b)$.

The construction uses normal functions throughout. Common fixed points of a set of normal functions are closed and unbounded. For unboundedness start above any bound and repeatedly take the supremum of all the images, including the current argument. At the supremum of the countably many stages continuity gives every required equality. At our countable stages there are countably many functions. For $p>0$, $d_p(f)$ is normal by induction on p. Indeed the fixed point requirements are nested as a increases. Each new stage includes the preceding enumerator among its requirements, so the first value strictly increases. At a limit the supremum of earlier first values satisfies every requirement and is the first such value.

Two comparisons will be useful. Increasing the base pointwise increases each operation weakly, since a fixed point of the larger normal function is fixed by the smaller. Apply induction first on p and then on a. Also $G_c$ increases weakly with c, including $c=0$ since the subsequent ranges consist of fixed points of G. Finally $d_q(G)(z)$ increases weakly with q. For $q<r$ and positive z, $d_r(G)(z)$ is fixed by $d_q(G)$ and is at least z. At zero the two values agree.

## One new base for each extra label

Define recursively

$$
f_0(t)=\omega^t,\qquad
T_i(0)=1,\qquad T_i(t)=V_i(t:1;0)\quad(t>0),\qquad
f_{i+1}=T_i.
$$

Here $V_i$ uses base $f_i$. The value $T_i(0)=1$ is a convention, separate from placing 1 at position zero. At positive t, $T_i(t)$ is the first common fixed point of $d_q(f_i)$ for $q<t$. Thus $T_i$ is normal. The next position adds the requirement of being fixed by $d_t(f_i)$, whose value at 1 is already $T_i(t)$ for $t>0$. At a limit take the union of the requirements. Every $f_i$ dominates $\omega^{(-)}$. At a positive argument the next base returns a fixed point of the preceding base at least as large as the argument. In particular all our principal values are additively indecomposable.

Put

$$
 L_i=V_i(1:1;0)=f_{i+1}(1),\qquad
 \Lambda=\sup_{i<\omega} L_i.
$$

So $L_i$ is the first fixed point of $f_i$. Here $\Lambda$ is local notation for this particular limit.

| Expression | Meaning |
|---|---|
| $L_0$ | $\varepsilon_0$ |
| $T_0(2)$ | $\Gamma_0$ |
| $T_0(\omega)$ | Small Veblen ordinal SV |
| $L_1$ | Large Veblen ordinal LV |
| $L_2$ | First closure under sums and the first two levels of symbols |
| $L_{i+1}$ | First closure under sums and all symbol levels through i |

Each level is strictly higher. Indeed $T_i(1)=L_i$ and its first fixed point exceeds this value.

## Why these are the closure ordinals

We give details because a fixed point can now occur **at a position**, in addition to the familiar collapse at an entry.

At one base, order symbols lexicographically by the entry at the highest differing position. Suppose U precedes W and y is W's value. Then U has value below y if every entry of U is below y. Equality occurs precisely when its lowest nonzero entry equals y and all the other entries are below y. Otherwise U has value above y.

To see this, at the differing positive position p let the smaller entry be a, using G for the common higher base. The larger value y is fixed by $d_q(G_a)$ for all $q<p$. This remains true with lower entries filled on the larger side, since any further positive slot produces a fixed point of the current base, hence a member of its range. As we read a lower slot q on the smaller side with entry $c<y$, the equality $d_q(G_a)(y)=y$ supplies all analogous requirements at the remaining lower slots for the updated base. At an entry equal to y we get y if we stop there, and strictly more with any subsequent positive entry. At a larger entry we overshoot. At position zero use strict increase. If the first differing position itself is zero, strict increase suffices immediately. Throughout, every entry is at most the value and is strictly smaller if followed by a nonzero entry. This follows from normality of each diagonal and the strict increase on supplying another positive entry.

Now any fixed point y of $T_i$ is closed under sums and level i symbols on **positions and entries** below y. Compare to the single 1 at position y. It is also fixed by all preceding bases and has their closure properties. In particular $L_{i+1}$ cannot be generated from smaller ordinals by the operations through level i.

Conversely, let $\delta$ be the first positive ordinal not expressible from smaller ones by these operations and addition. Then $\delta$ is additively indecomposable, and writing it as a power of $\omega$ shows $\omega^\delta=\delta$. Suppose a base f fixes $\delta$. Every function obtained from f by a prefix of positive positions and entries below $\delta$ also fixes $\delta$.

For the last assertion induct in the lexicographic order of the prefixes. It is well founded, as seen by giving a prefix the decreasing-position sum of $\delta^p a$ over its entries. The empty prefix is given. For a nonempty prefix ending at $p:a$, the requirements on $\delta$ for $G_a$ at $q=0$ follow from the smaller prefixes ending at $p:c$ with $c<a$. For $0<q<p$, each $d_q(G_c)(z)$ with $z<\delta$ is the value at zero of a smaller prefix, so is below $\delta$ by induction. Continuity and inflation give $d_q(G_c)(\delta)=\delta$. Hence $\delta$ belongs to the range of $G_a$. Its index cannot be smaller than $\delta$ by nonexpressibility, so $G_a(\delta)=\delta$.

It follows that $T_i(\delta)=\delta$ for each permitted level in turn, by continuity and the values at smaller positions. Here the last step uses $T_j(z)<\delta$ for $0<z<\delta$ from the prefix with the single 1 at z. Start with the exponential base and repeat for $j=0,\ldots,i$. This proves the claimed first closures. In particular level zero uses the large Veblen ordinal in the cited definition. Every ordinal below $\Lambda$ has a finite spelling, by induction on its value. We make no identification of $\Lambda$ with a separately named ordinal.

## Normalization and comparison

Use nonincreasing sums of principal atoms. At positive levels unfold an empty prefix using $f_{i+1}=T_i$. Only level zero then needs a bare power. Delete zero entries. Insist that all positions and entries of a normal atom be strictly below its value.

* If a position equals the value, it must be the highest position p, with a single entry 1 there and no others. Indeed $T_i(p)\ge p$, and additional entries or increasing the 1 strictly increase this value. This symbol reduces to p.
* Otherwise only the last nonzero entry can equal the value. Compare its principal spelling with the candidate using the rule above. If absorbed, keep just that entry.

For cross-level comparison, a normal atom of level j with $j>i$ is fixed by $T_i$. It has a positive position at its own level, hence is fixed by its base and all the intervening bases. Conversely a fixed point of $T_i$ cannot have a normal principal spelling at level i or below, by closure. This tests position collapse directly. For entry collapse into a higher level compare to the 1 at the position equal to that higher atom. Equality requires the earlier entries and all positions to be smaller. A lower-level normal atom cannot absorb a higher-level constructor into itself.

For two distinct normalized atoms take the lower level first, or within a level the lexicographically earlier symbol. It is smaller exactly when **all its supporting positions and entries** are below the other atom. In the equal-level case the positions are already bounded by the highest position on the larger side. In the cross-level case use closure and the strict support condition. This gives recursive comparison and uniqueness of normal form. Sums compare at the first differing summand.

## Actual sequences

Write $a\langle x\rangle$ for predecessor or limit step. Step the last summand, retaining the prefix. For a limit final argument b use $b[x]$ there. A bare 1 disappears. A bare $\omega^{b+1}$ gives x copies of $\omega^b$. Normalize after these operations.

For a positive least occupied position p with entry a, and b zero or successor, use

$$
 c=a\langle x\rangle,\qquad q=p\langle x+1\rangle,\qquad D=d_q(G_c).
$$

Start at $s=G_a(b')+1$ for $b=b'+1$. At $b=0$ start at 1 when p is limit, or when $p=1$ and a is successor. In all other zero cases start at zero.

* If p and a are both successors use $D^{[x]}(s)$.
* Otherwise use $D(s)$.

Every branch is below the target, since the seed is smaller and the target is fixed by D. The two-successor case iterates the largest defining function, so converges to the first fixed point at or above the seed. At limit a the approximants lie between $G_c(s)$ and $G_{c+1}(s)$. The former are cofinal in the target, since their supremum satisfies all the eventual requirements, is at least the seed, and is bounded by the target. At limit p with successor a, the seed is positive. For any earlier position r the approximants eventually have $q>r$, hence are fixed by $d_r(G_c)$. This proves cofinality in the remaining case. Pointwise comparisons above give nondecreasing sequences. The conditions on s ensure the first common fixed point at or above s is the required one. For s zero or one this is the first positive common fixed point. Following a previous enumerated value we use its successor.

The position request uses $x+1$ so that $\mathrm{SV}[x]=T_0(x+1)$ exactly as in [221](221-arity.md). On finite positions it changes no predecessor. The earlier continuation to $\mathrm{SV}\cdot\omega^\omega$ also agrees, since $\mathrm{SV}=\omega^{\mathrm{SV}}$. Finally take $\Lambda[x]=L_x$. A useful consequence for every $i\ge0$ is

$$
 L_0[x]=(\omega^{(-)})^{[x]}(1),\qquad
 L_{i+1}[x]=T_i^{[x]}(1).
$$

## Checks

~~~sh
python3 -m unittest test_hydra_klammer.Arithmetic
~~~

[Ordinal implementation](../klammer.py) · [Tests](../test_hydra_klammer.py)

The tests translate 1,295 normal finite-slot values into the sparse notation and check both branches at 2 and 3 against [the earlier arithmetic](../gamma_steps.py). They include position absorption and the shift at SV. This checks finite instances of the conventions. The preceding mathematical argument is handwritten.
