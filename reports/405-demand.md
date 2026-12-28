# 405. A one-round test for the last runtime case

[Runtime row 14](../results/hits49.tsv) is case A of [392](392-latent.md).

~~~text
0100010110101000000101110100101110000111100011010
(λu.u u u) H
H = λa b.a b (a (λc.a (λz.c)) b)
~~~

We study weak-head β-reduction, with no η rule. The first step gives $H H H$. The following stack calculus is exact for this source. **It gives a finite lower bound only.** An infinite weak-head computation would rule out a full β-normal form. A finite one would leave the full-normalization problem to check separately.

## Four constructors and one inequality

Write $K_a=\lambda z.a$, $R_a=\lambda c.a(K_c)$ and $G(a,b)=a R_a b$. These are abbreviations for syntax, with fresh binders. Every operand needed by this machine is generated from H by K, R and G. At a round boundary H has an ordered argument list beginning with a and b. Its two forced contractions give

$$
 H\,a\,b\,\vec s\;\longrightarrow^2\;a\,b\,G(a,b)\,\vec s .
$$

Now expose a new H. A G at the head pushes its second component and then the relay of its first component, entering the first component at zero β-cost. A K consumes a stack entry. An R replaces the top argument u by $K_u$. Both enter their payload and cost one β-step. Each move follows a proper subtree of the current head until H appears or a necessary argument runs out. This proves closure and gives an exact step counter.

For a head t let $d(t)$ be the minimum starting stack length needed to get back to H **with at least two arguments**. Let $v(t)$ be the net stack change on success. These summaries need no information about the values already on the stack.

| t | $d(t)$ | $v(t)$ |
|---|---:|---:|
| H | 2 | 0 |
| $K_a$ | $1+d(a)$ | $v(a)-1$ |
| $R_a$ | $\max(1,d(a))$ | $v(a)$ |
| $G(a,b)$ | $\max(0,d(a)-2)$ | $v(a)+2$ |

Proof is by induction on the head. For example, R needs a top element to replace but does not reduce the length. G creates two elements before any further operation. Only the first component of G is needed for either number.

Consequently, a round starting with m arguments completes precisely when **$d(a)\le m$**, and the following height is $m+v(a)$. Failure means the head is a K or R with no argument, or an H with fewer than two. In each case β-reduction exposes a lambda. Therefore weak-head divergence is equivalent to maintaining this single inequality at every reachable boundary.

The obstacle is in predicting the *next* a. An R can leave the length unchanged while increasing a future demand by one. For example, starting at height two, round 7 ends at six and round 10 is back at two. At round 9,146 the traversed constructor path for a is KKKKRGGK followed by H. It has $v=-1$ but $d=5$. The net loss alone would suggest that three arguments suffice. The initial four K's and the subsequent relay need five before the compensating pushes become available.

## Finite evidence

Run `python3 -BO stack49.py`. The [implementation](../stack49.py) starts from the BLC string and compares the first 16 complete rounds to direct substitution. It checks the demand inequality and predicted height on every round. The β count includes the opening contraction.

| Rounds completed | β-steps | Current height | Peak boundary height | Largest demand |
|---:|---:|---:|---:|---:|
| 10 | 35 | 2 | 6 | 4 |
| 1,000 | 4,282 | 53 | 59 | 4 |
| 10,000 | 43,816 | 303 | 305 | 5 |
| 200,000 | 881,975 | 3,890 | 3,895 | 6 |
| 2,000,000 | 8,800,265 | 43,604 | 43,609 | 6 |
| 12,000,000 | 52,790,772 | 264,218 | 264,220 | 6 |

The final head still has at least two arguments. This gives a **strict lower bound of 52,790,772 β-steps** on any weak-head completion. The last observed return to height two occurs at round ten. The largest observed one-round decrease is two. Extending either observation to every round needs proof. A useful next target is a bound on the number of relays that can successively wrap one particular stack entry before that entry reaches the head.

> **Follow-up.** [The relay proof](407-relay.md) settles case A by weak-head divergence. See also [the automatic entrance test](408-aha.md) and [its converse](409-converse.md).
