# 348. A descent that cannot skip the old record

A larger ordinal does not guarantee a larger numerical value at a fixed input. Can we prove that the new benchmark for the [61-bit hydra](347-levels.md) really beats the strongest one from [344](344-growth.md)?

**Yes.** Use full β-normalization without η and the literal numeral index on $C_n=\lambda f x.f^{[n]}x$ for $D=\lambda m.m\,H\,m\,m\,m\,m$, $H=\lambda g a b y.y\,g\,g\,a\,b\,y$. Use precisely [the sequences of 345](345-klammer.md#actual-sequences), with x calls at a successor. Write

$$
 S=\mathrm{SV},\qquad B=S\cdot\omega^\omega=\omega^{S+\omega},\qquad
 L_1=\mathrm{LV}.
$$

For every $x\ge3$,

$$
\boxed{F_{\mathrm{LV}}(x)\ \ge\ F_{B+1}(x)\ >\ F_B(x)}
$$

and for every $j\ge0$,

$$
\boxed{F_{L_{j+1}}(x)\ \ge\ F_{L_j+1}(x)\ >\ F_{L_j}(x).}
$$

In fact the first inequality of the second display holds with any larger index below $\Lambda$ in place of $L_{j+1}$. These results apply in particular at $x=n^n$ in the [output bound](347-levels.md). They compare actual reference functions. The hydra itself still has only lower bounds.

## What must a descent visit?

At fixed x, step by predecessor or fundamental sequence until zero. This terminates by well-ordering. Each step weakly decreases the row value at x. A limit step preserves it by definition and a predecessor step decreases it strictly since all rows are at least successor.

Call A a barrier here if every limit $\beta>A$ in the notation has $\beta[x]>A$. Every descent from above A must then visit $A+1$ before reaching A. This is the source of the extra successor in the theorem.

The elementary barriers 1 and $\omega$ work for all $x\ge3$. At a limit sum the nonempty suffix stays positive. For a power with successor exponent, the first step produces x copies. A limit exponent steps to at least 2 by induction. A symbol with positive slots gives an epsilon number if a positive slot remains, since all its values are fixed by the base which dominates $\omega^{(-)}$. If the last slot disappears without replacement, the only case needing care is a single 1 at position 1 with zero or successor final argument. This produces x iterations of the base from at least 1, already above $\omega$. In the positive new-position case starting at zero with no other slot, the first turn gives 1 and the second already has a positive slot. This proves both elementary claims.

## The principal barriers

Let $A=L_j$, or let $A=S$ with $j=0$. We prove simultaneously for all $x\ge3$ that any limit $\beta>A$ has $\beta[x]>A$, by induction on $\beta$. The simultaneous quantifier permits the $x+1$ call for a position.

A sum with several summands has prefix at least A since A is additively indecomposable. Its positive suffix remains positive. For $\omega^b>A$, necessarily $b>A$ since $\omega^A=A$. A limit b uses induction. At $b=c+1$, even $c=A$ gives $A x>A$.

A positive-slot atom of level $i>j$ either retains a positive slot at that level, giving at least $L_i>A$, or releases x iterations of $f_i$ from at least 1. In the latter case the first two iterations give at least $T_{i-1}(L_{i-1})$. This is strictly above $L_{i-1}$, and for $i=1$ also strictly above $S=T_0(\omega)$ since $L_0>\omega$.

For a positive-slot atom of level $i\le j$ compare with A written as the single 1 at position t in level i. The appropriate t is

* 1 at the defining level for $L_j$,
* $\omega$ at level zero for S,
* A itself at any lower level, since $T_i(A)=A$.

The [comparison rule](345-klammer.md#why-these-are-the-closure-ordinals) gives a convenient test for exceeding A. A highest position above t suffices. At t the symbol must have more than just the single 1. With smaller positions an entry must exceed A, or equal A with another nonzero entry following it.

A positive limit final argument stays positive. If it was above A, it stays above A by induction. The test therefore still succeeds. For a successor final argument, replacing it by its predecessor leaves a value at least A by the same test. The seed for the actual step adds one, hence exceeds A, and the subsequent functions are inflationary.

It remains to consider final argument zero. At the least occupied positive slot p replace the last entry a by $c=a\langle x\rangle$ and temporarily stop there. Denote the resulting value by H. The actual step applies $d_q(G_c)$ to the prescribed seed, once or x times, with $q=p\langle x+1\rangle$. Its value at zero is H.

* If $H>A$ we are done. If $H=A$ and a was a successor, the actual step either starts positive or makes at least two calls. Strict increase gives a value above A.
* For limit a, the new entry c exceeds 1. If $a>A$, then $c>A$ by induction. Inspecting the three cases of the test shows $H>A$. In particular reducing a limit entry at position t cannot turn it into the single 1 there.
* If $H<A$, the only possible crossing removed a sole 1 at a position $p>t$. Indeed a surviving positive last entry preserves the highest position, and a predecessor of a value above A is still at least A. Removing a last 1 with higher entries present could at worst leave equality, either with the single 1 at t or with a formerly nonfinal entry A.

In that last case, for limit p the position $q=p[x+1]$ is still above t. This uses the elementary barriers or the induction hypothesis when $t=A$. The branch is $T_i(q)>A$. For successor p we have $q\ge t>0$. Starting at zero, the first call gives 1, the second $T_i(q)\ge A$, and the third strictly more. This proves the barrier. The third call matters. At $x=2$ the limit $T_0(\omega+1)$ steps exactly to S.

## Getting past the previous bound

Put $E=\varepsilon_{S+1}$. This is the first epsilon number strictly above S, since $S$ is fixed by the epsilon enumeration. It lies below LV by closure. Every descent from LV meets E.

To see this, for $\beta>E$ prove $\beta\langle x\rangle\ge E$ by induction. Successors and sums are immediate. For a power use that E is an epsilon number, as before, allowing equality. A positive-slot step above E is strictly above S by the preceding proof. If its result is an epsilon number, it therefore reaches at least E. The only possible exception is the release of the level-zero base from a single 1 at position 1. Here $\beta=\varepsilon_{c+1}>E$ and the seed $\varepsilon_c+1$ already exceeds E. Higher bases at positive inputs yield epsilon numbers.

At E the branch is x exponentiations of $\omega$ starting at $S+1$. The first gives $S\cdot\omega>S+\omega$, so the second exceeds B. It remains to show that no limit in $(B,E)$ skips B. Every principal summand strictly between S and E is an ordinary power, since there is no intervening epsilon number. For sums retain the prefix as before.

First, a limit in $(S+\omega,E)$ stays strictly above $S+\omega$. For a sum whose leading term is S use the elementary barrier at $\omega$ on the suffix. A larger leading term is at least $\omega^{S+1}=S\cdot\omega$. For a single power the exponent exceeds S. A limit exponent stays above S by the principal barrier and a successor exponent gives at least $S x$.

Now consider a single power in $(B,E)$. Its exponent exceeds $S+\omega$. A limit exponent stays strictly above this by the preceding paragraph. A successor exponent yields at least x copies of B. Hence the descent from E must visit $B+1$. Applying the numerical observation at the start proves the first display.

## Checks and limitations

~~~sh
python3 -m unittest test_hydra_klammer.Arithmetic
~~~

[Step implementation](../klammer.py) · [Boundary checks](../test_hydra_klammer.py)

The tests include the equality at two, the strict step at three, the earlier sequence for B, and sampled comparisons across the levels. The proof uses the specified fundamental sequences. It gives no general pointwise comparison rule for arbitrary pairs of ordinal indices.
