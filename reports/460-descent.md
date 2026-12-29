# 460. A 68-bit contender creates its own obstruction

This program makes one enormous numeral successfully and then runs into a recursive copy of its own computation. **It has no full β-normal form.** The obstruction is uniform in the size of the numeral. The first failing case of the auxiliary family with seed M has index three.

Use full β-reduction without η, with left-associated application and square brackets for iteration. Say $C_n=\lambda f x.f^{[n]}x$, $M=C_2$ and $T_m=\lambda g f y.y\,g\,f\,m$. Put $T=T_M$, $F=\lambda x.x\,x\,x$.

~~~text
(λm.m (m F) T_m) M
01000101100110000101101010000000010101101110110111100000011100111010
~~~

The source shares M inside the body of the outer abstraction. Consequently the last operand in the body of $T_m$ has one-based index four. The program reduces to $M(M F) T$ and then to $F^{[4]} T$ in seven contractions in total. Our conclusion concerns normal forms, the score relevant to BBλ. We do not infer weak-head divergence from a divergent subterm.

## Two exact launches

Write
$$
 E=T T T,\qquad W_0=T,\quad W_{i+1}=T W_i,\qquad Z_i(h)=W_i h M M.
$$
The first two F applications yield $F T\to E$ and $F E\to E E E$. In fact $E q\to^*q T T M$, so $E T\to^* E M\to^* M T T M\to^* W_2 M$. Hence
$$
 E E\to^* E T T M\to^* W_2 M T M\to^* W_2 M M M=Z_2(M).
$$
Here $W_i h T\to^* W_i h M$ for $i\ge1$ by the rule of T. The [checker](../descent68.py) counts 14 head steps from $E E$ to $Z_2(M)$, then 73 more to the left spine of 18 copies of M followed by $T,M,M,M$. Thus the index t of this numeral is $H(a_{18})$ in [454](454-feedback.md), using $a_1=2$, $a_{i+1}=2^{a_i}$ and $C_n T M M M\to^* C_{H(n)}$. Only $t\ge4$ is needed here. This proves
$$
 F^{[2]} T\to^* C_t E .
$$

For any positive n the separate E iteration satisfies
$$
 E C_n\to^* W_n M,\qquad E^{[2]} C_n\to^* W_n M T T M
 \to^* W_n M M T M =_\beta Z_n(M) M.
$$
To justify the final conversion, descend by $W_{i+1} h M\to^*W_i(W_i h) M$. The prefix $W_n M M$ reaches $T b M$ for some b. Now $T b M T\to^* T b M M$. This establishes a common reduct, without assuming that any huge iterate is normalizing.

Since $E T\to^* E M$, the same argument gives $E^{[2]} T=_\beta Z_2(M) M=_\beta C_{2^t}$. The checker also replays 90 head contractions to the same 18-copy spine with one extra M. Consequently
$$
 E^{[4]} T=_\beta Z_{2^t}(M) M .
$$

## The obstruction at three

For the M seed the earlier cases all normalize. $Z_0(M)$ reaches four copies of M applied left to right, $Z_1(M)$ reaches $T(T M) M M$ giving $C_{H(2)}$, and $Z_2(M)$ was computed above.

**Lemma.** For every $i\ge3$ and every non-erasing term b, $Z_i(b)$ has no full normal form. Here non-erasing means every abstraction uses its bound variable.

To see where the recursion is hidden, introduce $R(h)=T(T h) M M$. Two direct reductions are
$$
 Z_{i+1}(b)\to^*Z_i(W_i b),\qquad
 Z_1(h)\to^*R(h)\to^* h\big(h(T h M)\big) M .
$$
The descent takes five contractions, the move from $Z_1$ to R also five, and the last display from R takes ten. Leave the outer h and final M alone. Focus on the inner $h(T h M)$.

* When $h=W_1 b$, the inner term reduces in 22 head steps to $R(b)\,b\,M\,M\,b\,M$. Indeed it reaches $(T h M) T b M$, then $h(h M) M b M$. The subexpression $h(h M)$ reaches $(h M) T b M$ with $h M\to^*T(T b) M$. The next T argument becomes M by the rule for T, exposing $R(b)$.
* When $h=W_2 b$, the inner term reduces in 11 head steps to $R(h)\,b\,M$. Indeed it reaches $(T h M) W_1 b M$, then $W_1 h M M b M=Z_1(h)\,b\,M$. This time the R term is **identical to the one we started with**.

Thus $Z_3(b)$ descends to $Z_2(W_2 b)$, then $Z_1(W_1(W_2 b))$. The first bullet exposes $R(W_2 b)$ as a subterm. The second reproduces this exact subterm indefinitely. For larger i, descend until the index reaches three. This constructs an infinite β-reduction inside every such term.

For completeness, in the non-erasing calculus this excludes a normal form. Here is a proof. Non-erasure is preserved by β-reduction. If one leftmost-outermost step in a non-erasing term gives a strongly normalizing term, its source is strongly normalizing too. At a head redex $(\lambda x.A)B$ with possible further arguments, the contractum contains $A[B/x]$ and all further arguments. Thus B is strongly normalizing because x occurs, and A is strongly normalizing since any infinite sequence in A survives substitution. A reduction avoiding the head contraction therefore has finite length. If the head is contracted after reducing inside those components, the result is a reduct of the original contractum, by following the reductions in A, in every copy of B, and in the further arguments. It too is strongly normalizing. The same implication passes through leading abstractions and arguments of variable-headed spines, where reduction can proceed only in the component terms. These are all the contexts of a leftmost-outermost redex. By standardization, any term with a normal form reaches it by leftmost-outermost reduction. Induction backwards along that finite path proves strong normalization in this calculus. This contradicts the infinite sequence above and proves the lemma.

## Back to the literal

Apply the lemma at $2^t\ge3$. The non-erasing term $Z_{2^t}(M) M$ admits the same infinite internal reduction and hence has no normal form. By confluence neither does $E^{[4]} T$. Now the third F application produces three copies of $C_t E$. The first two reduce to $E^{[t]}(C_t E)$. Its innermost application satisfies
$$
 E(C_t E)\to^*(C_t E) T T M\to^* (E^{[t]} T)\,T\,M .
$$
Since $t\ge4$, this contains $E^{[4]} T$. All the terms are non-erasing, including the fourth F application. The same infinite internal reduction argument now rules out a full normal form for the original 68 bits.

## Replay

~~~sh
python3 -BO descent68.py
python3 -BO -m unittest test_descent68
~~~

The finite checks replay the source, both launches and the two exact contextual reductions with a free parameter. The arbitrary-index descent and the non-erasing argument are mathematical proofs.
