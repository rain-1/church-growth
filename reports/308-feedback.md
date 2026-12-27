# 308. Spending the current answer on the next iteration

> **Later result.** [The word evaluator](311-words.md) and [the matching lower bound](312-double.md) place the 47-bit program below the hyper-Ackermann diagonal. The original argument below is preserved.

How much difference does one extra copy of g make?

~~~text
R = λm.m (λg a y.y g   a y) m m m    41 bits
P = λm.m (λg a y.y g g a y) m m m    47 bits
00010101011000000001010101101110111011010101010
~~~

Both return a literal Church numeral on **every** Church input. Write r and p for the indices. Use full β-normalization without η, $C_n=\lambda f x.f^{[n]}x$, and the [hierarchy with x repetitions](167-landmarks.md). Superscript brackets denote iteration. For $n\ge6$ put $L=F_{\omega^{n-1}}$. Then

$$
r(n)< L^{[2]}(n)
< F_{\omega^{n-1}+n-1}(n^n)
< p(n).
$$

Thus P eventually beats the [strict winner through 41 bits](267-record-race.md), even with running maxima. The comparison with R itself needs no census assumption. We can now also [put a ceiling on P](309-projection.md). Whether P beats $F_{\omega^\omega}(n)=F_{\omega^n}(n)$ or even approaches the $\varepsilon_0$ diagonal is open here.

## A clock available at every intermediate result

Fix $n\ge2$ and $M=C_n$. Define

$$
X_0=M,\qquad X_{i+1} a y=y\,X_i\,X_i\,a\,y,\qquad
p_i(n)=\operatorname{index}(X_i M M).
$$

The stronger statement is uniform in $i\ge2$,

$$
\boxed{p_i(n)>F_{\omega^{i-1}+n-1}(n^n).}
$$

P takes $i=n$. Numericality follows from [note 186](186-polymorphic.md). Here are the comparison facts we use from [note 187](187-skip.md).

* Our trees have leaves $X_j$ and literal numerals of index at least n. A map f starts at M and may repeatedly have a tree put on its left. Write $|f|(x)$ for the index of $f C_x$ for $x\ge n$. Every such index exists. Every map dominates M pointwise, since the first-order tests allow the new left application to be skipped. In particular $|f|(x)\ge x^n>x+1$.
* In paired tree comparisons one can replace any $X_j$ by M on the smaller side, leaving other subtrees unchanged. Applying paired operators to the same map gives pointwise comparison of the indices. The tree relation is saturated under β-equivalence. These are restricted substitution rules, with no assumption that arbitrary lambda contexts preserve size.
* Put $s(x)=x+1$, $D_0 b(x)=b^{[x]}(x)$ and $D_{d+1}b(x)=(D_d^{[x]}b)(x)$. For an increasing b at least s on this tail, $|f|\ge b$ implies $|X_j f|\ge D_{j-1}b$ for $j\ge1$.

Here is the useful replacement. Fix $i\ge2$, put $T_0=X_{i-1}$, $T_{k+1}=X_{i-1}T_k$, and take **any** such map f. Write $v=|f|(n)$. Then

$$
T_{k+1} f=(f X_{i-2} X_{i-2}) T_k f,\qquad
f M M=C_{n^v}.
$$

The second identity follows from $f M=C_v$ and $C_v C_n=C_{n^v}$. Pair the first parenthesis with $f M M$, append the common $T_k$, then apply the two operators to f. We obtain a pointwise inequality

$$
|T_{k+1} f|\ \ge\ |T_k^{[n^v]} f|.
$$

The earlier proof used just two calls. The new clock depends on the **current map**, which will change at every step of an iteration.

## Moving a bound at n to a much larger argument

Let $d=i-2$. Applying the last inequality at $k=0$ and using the transfer for $X_{i-1}$ repeatedly gives

$$
|T_1 f|(n)\ \ge\ (D_d^{[n^v]}s)(n).
$$

For any increasing $b\ge s$, $D_db(x)\ge b(b(x))$ on our tail. At zero there are at least two iterations, and raising d only increases the operator by further inflationary iterations. Consequently $b_v=D_d^{[v]}s$ satisfies $b_v(n)\ge n+1+v$. Since $n^v\ge v+1$, one more transformation gives

$$
|T_1 f|(n)\ge D_d b_v(n)\ge b_v(b_v(n))>b_v(v)
 =D_{d+1}s(v)=F_{\omega^{i-1}}(v).
$$

The extra transformation pays for changing the argument from n to v. No monotonicity of the unknown map f was used.

Now induct on $k\ge1$ to prove

$$
|T_k f|(n)>F_{\omega^{i-1}+k-1}(|f|(n)).
$$

The first step was just proved. In the next step each of the $n^v$ successive maps on the right is again an admissible map. By induction each improves its value at n by at least one call of the indicated increasing function. Keeping v calls gives the successor row, with strictness already at the first call. Finally $X_i M M=T_n M M$ by the Church iteration rule, and $|M|(n)=n^n$. This proves the box.

For R the two-call upper bound is [note 167](167-landmarks.md). One successor row above L already supplies more than two calls on the larger input. Since the new lower bound increases with n on this tail, it beats the whole prefix of R once the finitely many early values are absorbed. For unshared numeral sizes the same proof applies after $k\mapsto5k+6$.

## Reusing the result

[omega47.py](../omega47.py) recognizes $Q_1(\ldots(Q_j H))\,m\,m\,m$ under the input binder, with $H g a y=y g g a y$ and a nonempty list of application trees on m. The [clock product rule](173-quadratic.md) gives $i=\prod_l q_l(n)\ge n$ on the positive tail. Each factor is a power of n. At zero the bracket gives I or H. Either one on three zeros gives zero. At one each input tree gives $C_1$. Applying $C_1$ to the abstraction H gives H by β, and the final applications give $C_1$. Thus every recognized source is strict.

Run `python3 omega47.py` and `python3 -m unittest test_omega47`. The tests include small β reductions of the clock identity, boundary inputs and independent computations on finite ordinal notations. The large inequalities are handwritten proofs. A bounded reduction that prints a long initial string of unary letters would not establish even numericality.
