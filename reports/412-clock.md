# 412. A double-square clock defeats its own launch

**Row 70 of [406](406-feedback.md) has no full β-normal form.** The same program can construct a closure which, on a Church numeral n and a rigid operator g, performs $2n^2$ applications of g. Its actual run supplies an entirely different kind of argument.

~~~text
0001000110100001100101100010000001111001100110110
λ_.(λx.x x) U
U x = x (x I P_x)
P_x = λa b.x(b(b a))
I = λy.y
~~~

We use full β-normalization without η. The program itself reaches weak head immediately because of the outer binder. All the binders in its body are used. By [398](398-lower.md) an infinite β-path in that body suffices. We write $u\succ v$ if a finite reduction of u contains v as a subterm, possibly the entire result. When iterating this relation we will pay at least one actual contraction on each return.

## A family that survives adding another layer

Put

$$
 A=P_I P_U,\qquad T=P_A,\qquad L(t)=P_t I .
$$

In particular $A b\to^* b(b P_U)$. As calculated in [406](406-feedback.md), the closure $P_A$ on $g,C_n$ produces $g^{[2n^2]}P_U$. To see what the launch does to it, look at the following two properties of a term t.

1. $t I\to^*P_A I$.
2. On any argument z, $t z\succ z I$.

The second property is a subterm assertion. We never replace $t z$ by $z I$ in a context that needs to keep the result.

The constructor L preserves the first property and provides the second automatically. Indeed

$$
 L(t)I\to^*t(I(I I))\to^*t I,\qquad
 L(t)z\to^*t(z(z I)).
$$

Thus every $L^{[i]}T$ for $i\ge1$ has both properties. The initial T has the first by definition.

## The return

Consider $U t$ with both properties. After the first contraction its operand contains

$$
 t I P_t\to^*P_A I P_t\to^*A E\to^* E(E P_U),
 \qquad E=P_t(L(t)).
$$

Now $E P_U\to^*t Z$ where $Z=P_U(P_U L(t))$. By property 2 this contains, after some reductions,

$$
 Z I\to^* U(P_U L(t)).
$$

For any y, $U(P_U y)\succ U y$ since the first step creates the subterm $P_U y I$ which reduces to $U y$. This gives the return

$$
 \boxed{U t\succ U L(t).}
$$

With $t=T$ we have no need to assume property 2. In the previous display for E, use both copies instead of descending immediately into the second one.

$$
 E(E P_U)\to^* T\big((E P_U)((E P_U)L(T))\big).
$$

The inner $(E P_U)L(T)$ reduces to $T Z L(T)=P_A Z L(T)$, hence to $A(L(T)(L(T) Z))$. The occurrence $L(T) Z$ supplies $Z I$ by property 2 for $L(T)$. This proves the base return as well.

Finally $U U\to^*U A\to^* A V$ with $V=P_U T$ since $U I\to^*P_I$ and $A I\to^*P_U$. This gives $V(V P_U)$, containing $V P_U\to^*U(P_U(P_U T))$. Two applications of the auxiliary rule give $U T$. Each return uses a fresh contraction of U. Repetition produces an infinite path, completing the proof.

## What was automated?

[The path search](../clock49.py) starts with the displayed macros, the two properties, and a small set of possible constructors. It tries four placements of P and I, discovering $P_t I$ and the finite paths for the base launch, the preservation conditions and both returns. It uses breadth-first search, limited to 15,000 states and depth 32 per question. A head edge h contracts one macro redex or uses property 1. An a edge does the same on the right operand. The l and r edges descend into subterms. Only a root c edge can invoke property 2. The latter three edges are disabled for exact-reduction goals. The successful paths are displayed by the script. The hypotheses and decomposition into goals were supplied by hand.

## Follow-up of all 53 questions

The [new ledger](../results/feedback49.tsv) retains the original row numbers and bit strings. In addition to 70, the strict tables of [410](410-tables.md) prove full divergence for **71, 229, 288, 289, 301 and 310**. For this follow-up we also allow up to eight further head contractions of each relevant core, checking terms up to 1,000 bits. Rows 301 and 310 lie in the wrapper family of [411](411-wrapper.md), which was excluded from the separate transfer experiment. Row 229 needs two extra contractions.

This leaves **46 open in this pass**. In the full 326-program probe the current totals are 247 full divergences, 33 smaller normalizers and 46 unknowns. A source may be known elsewhere. The three numerical probes do not give a classification by themselves.

~~~sh
python3 -BO clock49.py
python3 -BO feedback49.py ../lambweh > /tmp/feedback49.tsv
diff -u results/feedback49.tsv /tmp/feedback49.tsv
~~~

Use the [same Lambweh revision](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7) as in 406. The inductions are handwritten.

> **Follow-up.** [Reports 413](413-bridge.md) and [414](414-roots.md) reduce these 46 questions to 23.
