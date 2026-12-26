# A 41-bit function between consecutive hyper-Ackermann values

Let $C_n=\lambda f x.f^n x$. Apply a closed program to $C_n$ for each $n\ge0$, fully β-normalize without η, and require a literal Church numeral $C_{u(n)}$ every time. Charge only for the program. Compare the **index** $u$ with a reference function $F$. For running maxima in bits compare $5\max_{i\le n}u(i)+6$ with $5F(n)+6$. All the functions below are increasing on a tail and unbounded, so the same comparisons work.

Write $J=F_{\omega^\omega}$ in the convention below. The 41-bit program R from [note 162](162-transformers.md), with output index r, satisfies

$$
\boxed{J(n-1)<r(n)<J(n)<r(n+1)}\qquad(n\ge6).
$$

Moving one input forward reverses the comparison with the reference value. The source uses Tromp's [wCubed operator](https://github.com/tromp/AIT/blob/c134cf1a737b4711ea515e2500d9bcac54ea5d3e/fast_growing_and_conjectures/wCubed.lam).

```text
H h f y = y h f y
R n     = n H n n n
00010101011000000001010110111011010101010
```

Here are the other comparisons. Brackets mean iteration, so $f^{[2]}(n)=f(f(n))$. Each inequality holds eventually.

| Bits | Program | Lower bound, strict | Upper bound, strict | At zero |
|---:|---|---|---|---|
| 33 | [Winner through 34](39-diagonals.md) | $F_\omega(n)$ | $F_\omega^{[2]}(n)$ | $C_0$ |
| 37 | [Winner through 38](84-ceiling38.md) | $F_{\omega+1}(n)$ | $F_{\omega+1}^{[2]}(n)$ | $C_0$ |
| 41 | $R$ | $J(n-1)$ | $J(n)$ | $C_0$ |
| 45 | $\lambda n.(n\,n)\,H\,n\,n\,n$ | $J(n)$ | $J^{[2]}(n)$ | $I$ |
| 49 | $\lambda n.(n\,n)\,H\,n\,(n\,n)\,n$ | $J(n)$ | $J^{[2]}(n)$ | $C_0$ |

The 45-bit example normalizes everywhere and misses strict numericality only at zero, where $I=\lambda x.x$. The 49-bit example passes. We prove bounds for three infinite families and give a [recognizer](../landmarks.py). These are hand proofs, separate from the earlier census evidence. The 41-bit example has no claim to global optimality here.

## Which fast-growing hierarchy?

The literature calls the $\omega$ and $\omega^\omega$ levels Ackermannian and hyper-Ackermannian. See [Schmitz, section 2](https://arxiv.org/pdf/1312.5686#page=4). The precise recursion matters for a one-input estimate. We use **x** iterations, following the successor rule in [Tromp's w1CK](https://github.com/tromp/AIT/blob/c134cf1a737b4711ea515e2500d9bcac54ea5d3e/fast_growing_and_conjectures/w1CK.lam). Schmitz uses $x+1$. Our fundamental sequences are specified here.

$$
F_0(x)=x+1,\qquad
F_{\alpha+1}(x)=F_\alpha^{[x]}(x),\qquad
F_\lambda(x)=F_{\lambda[x]}(x).
$$

Below $\omega^\omega$, split off one copy of the last power in Cantor normal form. Put $(\gamma+\omega^{j+1})[x]=\gamma+\omega^j\cdot x$ and $(\omega^\omega)[x]=\omega^x$. In particular $F_1(x)=2x$, $F_2(x)=x2^x$, $F_\omega(x)=F_x(x)$. We work on integer tails starting at least at 6.

The useful part of the ordinal notation is executable as an operation on functions. Set $s(x)=x+1$ and

$$
(D_0g)(x)=g^{[x]}(x),\qquad
(D_{j+1}g)(x)=(D_j^{[x]}g)(x),\qquad L_j=D_js.
$$

Here $D_j^{[x]}$ transforms a **function** x times. If $\alpha=0$ or the last power in $\alpha$ has exponent at least j, then

$$D_j F_\alpha=F_{\alpha+\omega^j}.$$

At zero level this is the successor rule. At the next level x repetitions append x copies of $\omega^j$, exactly the fundamental sequence for the next power. Thus $L_j=F_{\omega^j}$ and $J(n)=L_n(n)$.

All operators here act on strictly increasing functions at least s. Each $D_j$ preserves this class, increases its operand strictly and preserves pointwise inequalities, including strict ones. This follows by induction from iteration. Increasing x increases both the argument and the number of improving steps. Also $D_{j+1}g\ge D_jg$. Consequently

$$L_{j+1}(x)\ \ge\ (D_j L_j)(x)\ \ge\ (D_0 L_j)(x)\ >\ L_j^{[2]}(x).$$

We only compare ordinal indices through such explicit expansions. A general assumption that larger ordinals give larger values at every fixed input would be unsafe.

## Why two calls suffice

Freeze the input n. All inner arguments $x\ge n$. A fixed application tree with m copies of its variable gives a clock $q(x)$ by replacing a leaf by x and an application with indices u,v by $v^u$. For $x\ge\max(6,m)$ both $q(x)$ and $x^{q(n)}$ are at most $F_4(x)$. Indeed $F_3(t)\ge F_2^{[2]}(t)>t^t$. One such call on a running bound pays for each of the $m-1$ internal nodes and one more pays for the final power. Also $n^x\le x^x<F_4(x)$.

Suppose $g\le p^{[2]}$ on this tail and $p\ge F_5$. Then **two calls of $D_0p$** from x provide $x+z$ calls of p, where $z=p^{[x]}(x)>2F_4(x)+3$. The last inequality follows already from two $F_4$ steps. This budget pays for any of the following updates, with room left over.

* $g^{[n^x]}(x)$ costs at most $2n^x$ calls.
* $x^{g^{[q(x)]}(x)}$ costs at most $2q(x)+1$ calls.
* $x^{g^{[x]}(q(x))}$ costs at most $2x+2$ calls.

For the third update one call reaches the seed. In either powered update a single final call from w at least x exceeds $x^w$. All three results are strictly below $(D_0p)^{[2]}(x)$. The important uniformity is that the factor two survives the update.

## The two earlier families

The β derivations and boundary inputs are in [note 42](42-tree-clocks.md) and [note 160](160-feedback-ladder.md). Here are the recurrences needed for the comparison.

* For $(\lambda b.b\,b)(\lambda t a.Q(a)\,t\,a\,a)$, start $h_0(x)=x^n$, use the second update with $g=h_i$ to get $h_{i+1}$, and return $h_{q(n)}(n)$. Strictness holds exactly when $Q(C_0)=I$.
* For $V_Q\,t\,a=a\,t\,Q(a)\,a$, form $H_0=V_Q\,V_Q$ and $H_{k+1}=V_Q\,H_k$. Again require $Q(C_0)=I$. For $H_0(n)$ start $h_0(x)=x^{q(n)}$, use the third update, and return $h_n(n)$.

For either sequence $F_i(x)<h_i(x)<F_{i+5}^{[2]}(x)$ simultaneously for all i. The seed bound starts the induction. Every update dominates $D_0$ on its operand and the two-call estimate proves the upper step. At the selected level $d=q(n)$ or $d=n$ we have $n\le d\le F_4(n)$. With $z=F_\omega(n)=F_n(n)>d+5$ we get

$$F_\omega(n)<h_d(n)<F_{d+5}^{[2]}(n)< F_{d+6}(z)\le F_z(z)=F_\omega^{[2]}(n).$$

The 33-bit winner uses the first rule with $Q(a)=a\,a$. The feedback recursion $H_{k+1}(x)=x^{H_k^{[x]}(q(x))}$ uses the third update again, now **without freezing** its input. Apply the estimate on the whole tail with $p=F_{\omega+k}$. Induction gives

$$F_{\omega+k}(x)< H_k(x)< F_{\omega+k}^{[2]}(x).$$

The 37-bit winner has $k=1$ and $Q(a)=a\,a$.

## Lifting the estimate through all transformer levels

From [note 162](162-transformers.md) use the family $R_{Q,C}(n)=Q(n)\,H\,n\,C(n)\,n$ with two trees. For positive indices write q,c for their clocks. For $n\ge2$ its exact index is

$$
r_{Q,C}(n)=(T_{q(n)-1}g_n)(n),\quad g_n(x)=x^{c(n)},\quad
(T_0g)(x)=g^{[n^x]}(x),\quad
(T_{j+1}g)(x)=(T_j^{[x]}g)(x).
$$

Indeed $C_x C_n$ supplies $n^x$, so $H\,C_n$ acts as $T_0$. Applying H again iterates the previous transformer on a function, then evaluates at x. This also explains the **minus one** in the level. All loops are finite by induction on the level. Keep n fixed inside the operators. Require n at least 6 and the two leaf counts.

**Transfer lemma.** For any $p\ge F_5$, if $g\le p^{[2]}$ on the tail, then $T_jg<(D_jp)^{[2]}$ there for every j.

The first update above proves level zero. For the successor, iterate the induction hypothesis x times on the pair of functions. The upper operand stays above $F_5$. Write $h=D_j^{[x]}p$. At argument x the resulting bound is $h(h(x))$. Now $h(x)=D_{j+1}p(x)=z$ and $h(z)\le D_{j+1}p(z)$ because z allows at least x transformations. This proves the lemma.

**Removing the five-level offset.** We need the sharper

$$L_j<T_jg_n<L_j^{[2]}\qquad(j\ge1).$$

The lower bound follows from $g_n>s$ and $T_j\ge D_j$ by induction. For $j=1$ apply level zero of the lemma x times starting with $p=F_5$. We reach $F_{x+5}^{[2]}(x)$. As in the previous section this is below $F_z(z)$ for $z=F_x(x)$, exactly $L_1^{[2]}(x)$. For the step from j to $j+1$, compare x successive transformations starting from $g_n,s$. The first uses the sharper induction hypothesis. For the remaining $x-1$ use the transfer lemma, now legitimate because $D_js\ge L_1\ge F_5$. The same $h(h(x))$ argument finishes the induction. The starting threshold is independent of j.

With $q(n)=n$ this gives
$$
J(n-1)=L_{n-1}(n-1)<L_{n-1}(n)<r_{Q,C}(n)
<L_{n-1}^{[2]}(n)<L_n(n)=J(n).
$$

With at least two leaves in Q we have $q(n)\ge n^n>n$. Hence the index exceeds $J(n)$ and is below $L_{q(n)}(n)<J(J(n))$, since $J(n)>F_4(n)\ge q(n)$. At zero the result is $C_0$ exactly when $Q(C_0)=C_0$ or $C(C_0)=I$. At one it is $C_1$. With a and b leaves the cost is $33+4(a+b)$. The sole 45-bit way to raise q in this family fails at zero. At 49 bits we can repair it with $C(n)=n\,n$. This proves minimality **within this template**.

## A finite target for the next census

For any **fixed** $\alpha<\omega^\omega$, expand $F_\alpha$ as a finite sequence of $D_j$ transformations on s in descending exponent order. If d is the largest exponent and m the sum of coefficients, $L_{d+1}(x)$ eventually beats this sequence since it uses x copies of $D_d$ and $x>m$. Hence even $J(n-1)$ eventually wins against every fixed such row at n. More explicitly, once $n-1>d+1$, even $L_{n-1}(n-1)$ exceeds $L_{d+1}^{[2]}(n-1)$, which exceeds $L_{d+1}(n)$. For the earlier families, $F_{\omega+k}^{[2]}<F_{\omega+k+1}$ on the tail. Any higher polynomial ordinal beats this upper bound eventually. To see the only limit step needed, two applications of $D_1$ to s give $F_{\omega\cdot2}(x)=F_{\omega+x}(x)$, and each higher polynomial contains either two such transformations or at least one $D_j$ with $j\ge2$.

Let b be the least source budget admitting a strict program that eventually beats **each fixed** $F_\alpha$ below $\omega^\omega$, with the starting input allowed to depend on $\alpha$. Let c be the least budget to beat **J itself**. The [38-bit ceiling](84-ceiling38.md) and the bounds here imply

$$39\le b\le41,\qquad b\le c\le49.$$

The next concrete job is to bound every strict 39- and 40-bit program by *some* fixed row. The open numericality questions are only part of that job. A conditional upper bound valid whenever a candidate is numerical suffices to rule it out. A strict witness above the fixed rows would lower the upper endpoint instead.

## Replay and limits

```sh
python3 landmarks.py
python3 landmarks.py --against 1,1
python3 landmarks.py --eventual --against diag
python3 -m unittest test_landmarks.OrdinalBounds
```

The target `1,1` means $\omega+1$ and `0,0,1` means $\omega^2$. The input lists coefficients from low to high. The code dispatches to these theorems on recognized syntax. Unsupported terms get no comparison. The tests include literal β checks at zero and one for 81 transformer tree pairs. They cannot establish the unbounded inequalities. The exact bounds refer only to the recurrence specified here. No priority claim or equality with a differently normalized named function is implied.
