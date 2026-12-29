# 422. A growing supply of identities

**Feedback rows 290 and 177 diverge at weak head.** Together with [423](423-copies.md) this finishes the four weak-head questions left by [419](419-portfolio.md). All numbers in these two notes refer to [the original 326 probes](../results/probe49.tsv). Use call-by-name weak-head β-reduction without η. The questions concern the original closed programs. The earlier full-divergence proofs alone would not have settled them.

## 290. The operator increments the padding

~~~text
0100011010000110000111001011100010000101110100010
(λu.u u) H
H x   = x (P x)
P a b = a (a I (Q₁ b))
Q₁ b  = λc.b c I
I x   = x
~~~

There are increasingly long runs of identities on the stack. Where do they come from? Keep the same definitions with $Q_d$ in place of $Q_1$ for any fixed $d\ge1$. Write $t\,I^m$ for t applied to m copies of I, and put

$$
 Q_m(t)=\lambda c.t\,c\,I^m \quad(m>0),\qquad Q_0(t)=t.
$$

These wrappers add their indices by directed reduction. Introduce the family

$$
 A_n=\lambda x.x\,(P(Q_n(x)))\,I^n .
$$

Thus $A_0=H$. We will show that every $H H$ in this family diverges, with any further arguments.

**Entrance.** $H I\to^*P I\to^*\lambda b.Q_d(b)$. Consequently, reducing under the remaining binder,

$$
 P H\to^*\lambda b.H(Q_{2d}(b))\to^* A_{2d}.
$$

**Reset.** For $n>0$, $A_n I\to^* I$. Indeed put $V=Q_n(I)$, so $V y\to^*y\,I^n$. We need $(P V)\,I^n$. Its first argument gives $V(V I (Q_d I))\to^*(Q_d I)\,I^n\to^*I$. Every remaining argument is I too. This is the reason for requiring at least one identity.

**Increment.** Use two indices, separating the identities inside P from the extra ones left outside it. Put

$$
 L_{i,n}=\lambda x.x\,(P(Q_n x))\,I^{n+i},\qquad i\ge0,\quad n>0.
$$

Thus $L_{0,n}=A_n$. Direct expansion gives $Q_m(L_{i,n})\to^* L_{m+i,n}$, and the same reset gives $L_{i,n}\,I\to^*I$. This implies the key identity

$$
 P(L_{i,n})\to^* L_{i,n+d}.
$$

Under the remaining binder over b, the inner occurrence $L_{i,n}\,I$ resets to I. The outer one therefore gives $L_{i,n}(Q_d b)$, reducing to $b\,(P(Q_{n+d}b))\,I^{n+i+d}$. This is precisely the required body.

Now $H H\to H(P H)\to (P H)(P(P H))\to^* L_{0,2d}\,L_{0,3d}$. A general round is

$$
 L_{i,n}\,L_{j,k}
 \longrightarrow^+
 L_{j,k}\,L_{n+j,k+d}\,I^{n+i}.
$$

Indeed the new operand is $P(Q_n(L_{j,k}))$. The two main indices remain positive. No identity in the suffix needs to run. The first step is forced and the remaining internal simplifications cannot increase finite head length by the [head-length lemma](407-relay.md). This rules out a finite head length.

[The recognizer](../padding49.py) looks at up to thirteen successive head states and accepts a pair of identical H operators for any of the first twelve positive d. It checks finite instances of the equations by β-normalization. The induction is handwritten.

## 177. An empty set of possible returns

~~~text
0100010110101000011000000101111001110100111100010
(λx.x x x) H
H x     = x (P x)
P x y z = x (y z) (x I)
~~~

This time we can reuse [Lambweh's optional return theorem](https://github.com/rain-1/lambweh/blob/02892ad/reports/127-optional.md). Compile the displayed four combinators, including I and the launcher, to their saturated bodies. Give a partial value a tag consisting of its name, its supplied arity and the tags of its arguments down to depth four. Keep a second table of *all* immediate decompositions recorded at a tag, so a call can inspect the complete child tags even after projection.

For each operator and operand tag the call table must include the result of every possible partial construction or saturated body evaluation. An operand with an empty set of possible returns gets a special marker. It may be passed or discarded, but forcing it has no results. Operator position has no such fallback. At weak head the root itself must have an empty result set.

Why does this exclude a real return? In a putative finite evaluation, a tag covers a suspended computation to a budget if either the computation takes longer than the budget or it returns a represented value with its captured arguments covered to the remaining budget. Induct on the size of the finite evaluation tree. A returning operand has a suitable tag by induction. An operand too slow to return in the remaining budget can be assigned any available tag, including the marker if needed, since no use of it could complete within the budget. A returning operator must have a recorded decomposition. The call inclusions now account for the actual result. The root would have a result, a contradiction.

The search found **68 constructor tags and 214 call rows**, including 59 empty rows and 12 with a skipped operand. The independent implication checker in [optional_returns.py](https://github.com/rain-1/lambweh/blob/02892ad/optional_returns.py) verified the table. The other three cases required different arguments in this investigation. Failure to close such a table has no semantic consequence.

## Replay

Use [Lambweh at 02892ad](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7) beside this project.

~~~sh
python3 -BO padding49.py ../lambweh
python3 -BO copies49.py
~~~
