# 310. When a computed answer becomes a loop count

Can we get the growth of [the 47-bit program P](308-feedback.md) by deleting an argument, or by changing where the operator gets copied? Here is a sufficient test that rules out two infinite classes of competitors. Its second branch handles counts computed by the very transformer being iterated.

Use $M=C_n=\lambda f x.f^{[n]}x$, full β-normalization without η. Only a literal $C_k$ scores k. Keep the largest score through the cutoff, even if some inputs diverge. Examine the templates

~~~text
H = λg a y. U
B = λm.m H m m
A = λm.m H m m m
~~~

U is an application tree over the three indicated variables. The [search](../neighbors47.py) through 49 bits requires them all to occur and the leftmost leaf to be y. The proofs apply more generally.

## Removing an argument

If the leftmost leaf is y, B **never** scores. At zero its result is I. For $n>0$, write $Y_0=M,\ Y_{i+1}=H Y_i$. Then $B M=Y_n M$ has the form $\lambda y.y\,u_1\cdots u_l$ after finitely many β steps. The rigid head cannot turn into a second binder in any reduction. This argument also works if a hidden argument diverges. We need no decision on full normalization.

## A grammar for three arguments

For A, try these three sorts. N denotes literal numerals, F maps on numerical indices and T transformations of maps. Reuse a numeral in any of the three positions.

| Expression | Sort |
|---|---|
| y | N |
| a | F |
| g | T |
| N | F or T as well |
| F applied to N | N |
| T applied to F | F |
| N applied to T | T |

If U admits N, **A is strict and P eventually wins**, on both indices and running maxima. There is no leftmost-leaf restriction here. For instance $y\,(g\,(a\,y)\,y)$ uses the result of a map as the next map. The larger $(g\,a\,y)\,g\,a\,y$ actually runs g as many times as the preceding $g\,a\,y$ says to. In contrast $y\,g\,g\,a\,y$ itself fails at the second g. A transformation has been supplied where a map is required. [Note 309](309-projection.md) uses stronger tests for that operation.

At zero the result is $C_0$. At one all leaves of the resulting U are $C_1$, and $C_1 C_1=C_1$ by β. For $n\ge2$ work on numerical tails from n. Maps must preserve or increase their argument. A numeral of index q at least n gives the map $u\mapsto u^q$ or the transformation $f\mapsto f^{[q]}$. On a transformation it gives its q-fold composition. These facts follow directly from the Church equations. Operations are realized by the corresponding lambda terms on all realized inputs. Starting with $Y_0=M$, the grammar proves inductively that every $Y_i$ transforms maps into maps. Hence $Y_n M M$ reaches a literal numeral. This argument does not require the functions on partially supplied arguments to have normal forms.

## A uniform bound on the transformer

Use $D_0 p(x)=p^{[x]}(x)$, $D_{d+1}p(x)=(D_d^{[x]}p)(x)$ as in [note 167](167-landmarks.md). Let $C=2+2\,\#\{\text{application nodes in U}\}$. Take $n\ge\max(16,C)$. For every $i\ge1$, increasing $p\ge F_5$ and map $f\le p^{[C]}$ on any tail from at least n, we claim

$$
Y_i f\ \le\ (D_{i-1}p)^{[C]}
$$

on that tail. In this calculation application denotes the numerical interpretation. We only require inflation of the real maps. Their increasing **upper bounds** support the comparisons.

Fix a final argument x. Put $V=D_{i-1}p$ and keep a numerical budget z, initially x. Evaluate the chosen derivation for U from its leaves upward, using $g=Y_{i-1}, a=f, y=C_x$. Within budget z store

* an N by its index at most z,
* a T by a list of length at most z of primitive transformations, each either g or $b\mapsto b^{[q]}$ with $q\le z$,
* an F by a starting map f or $u\mapsto u^q$ with $q\le z$, followed by such a list.

All lists are finite descriptions in the proof. A number can be promoted to either other sort at no cost. Applying N to T repeats a list, with length at most $z^2$. Applying T to F concatenates lists of combined length at most $2z$. One call of V covers either. The only other application reads out an F on a numerical argument at most z. We show that **two calls of V** suffice.

For $i=1$, g simply takes the n-fold composition. The list therefore calls its starting map at most $z^z$ times. Starting the upper calculation at z, either starting map is bounded by $p^{[C]}$ on that tail since $u^q\le u^u\le F_5(u)$ for $u\ge z$. For a smaller actual argument the same bound follows directly from $f(t)\le p^{[C]}(t)$ and $t^q\le z^z$ for $t\le z$ in the working tail. Thus $p^{[C z^z]}(z)$ suffices. Since $V(z)=p^{[z]}(z)>C z^z$, the next V call covers the result.

For $i\ge2$ write $D=D_{i-2}$. Track a current map bound $(D^{[l]}p)^{[C]}$ on the whole tail from x. Start with $l=z+1$. This covers even $u^q$ at $x\le u<q$ since one application of D at least doubles the number of calls of its operand. After z transformations the value is above $\max(u,q)$ and one more can apply p there. A g instruction increases l by one by the induction hypothesis. A q-fold composition increases l by at most z, since $D^{[z]}b\ge b^{[2^z]}$ for increasing $b\ge p$. Hence $l\le z+1+z^2$ at exit. At z, one further transformation supplies at least z calls of the last bound's base function, enough for C. Thus the numerical result is at most

$$
(D^{[l+1]}p)(z)\ \le\ V(V(z)),
$$

since $V(z)>z^2+z+2$ and $V(t)=(D^{[t]}p)(t)$. This proves the readout estimate. All elementary inequalities here already follow from $F_2(u)=u2^u$ and two or three of its iterates at $u\ge16$.

Each application in U has now spent at most two V calls. This proves the claim with the **same C at every height**. The unrestricted use of already computed numbers as counts costs extra V calls only at the corresponding syntax nodes.

## Removing the fixed seed

With $s(x)=x+1$ write $L_j=D_js=F_{\omega^j}$. On our tail $D_j F_5\le L_j^{[2]}$ for $j\ge1$. At one this follows from $F_{x+5}(x)\le F_{F_x(x)}(F_x(x))$. For the step, if $b\le p^{[2]}$ then $D_d b\le(D_d p)^{[2]}$ for all d. At zero two calls allow at least $2x$ iterations. At the successor iterate the comparison x times. For $h=D_d^{[x]}p$ the answer is bounded by $h(h(x))$, and the second diagonal call allows at least x transformations at $h(x)$. This proves the transfer. Now compare $D_j^{[x]}F_5$ with $D_j^{[x]}s$ by using the previous height's inequality on the first step, then that transfer on the remaining steps.

Since M as a map is bounded by $F_5$ from n, A's index is at most $L_{n-1}^{[2C]}(n)$. For $n>2C$ even one successor row on $L_{n-1}$ beats this. The [new lower bound](308-feedback.md) for P is larger still. Increase of the bounds in n and absorption of the finite prefix give the running-record result.

## The finite sweep

[The 1,604 three-argument programs](../results/omega47/neighbors.csv) include **227** grammar proofs. The two-argument obstruction excludes a further **11,654** sources, generated on replay without storing them. Independently count the syntax by fixing L leaves, first leaf y, with de Bruijn indices 0,1,2 for y,a,g. Each label sequence gives the Catalan number $\mathrm{Cat}_{L-1}$ of shapes. With p trailing copies the size is $10+4p+4L+\sum\text{indices}$. Requiring 1 and 2 somewhere after the initial zero and summing through 49 reproduces both totals.

| Bits | Three arguments | Grammar proofs |
|---:|---:|---:|
| 37 | 4 | 0 |
| 41 | 30 | 3 |
| 42 | 15 | 0 |
| 43 | 15 | 0 |
| 45 | 168 | 27 |
| 46 | 168 | 5 |
| 47 | 224 | 3 |
| 48 | 84 | 0 |
| 49 | 896 | 189 |

The separate observation columns use [demanded head reduction](224-relay.md) with at most 2,500 interned nodes and stop after 32 unary letters. At input two there were 923 wrong shapes, seven demanded cycles, 35 prefixes of length 32 and 639 exhausted searches. Among the 227 proofs, 209 showed `?` and 18 showed `32+`. The probes alone certified none of these enormous positive answers. A cycle during full readout need not be weak-head divergence of the original program. A wrong shape concerns just that input. Neither outcome excludes a later record. A blank theorem field makes no assertion about proofs elsewhere in the project.

~~~sh
python3 neighbors47.py --jobs 3
python3 neighbors47.py --lookup 00010101011000000001010110111011010101010
python3 -m unittest test_omega47
~~~

The search is exhaustive only in the specified grammar. It supplies no minimum length or new partial winner at $\varepsilon_0$.
