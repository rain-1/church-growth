# 566. How quickly must a program expose its argument?

[The census](565-observe.md) · [Automatic tests](../observe565.py) · [Earlier work on captured arguments](558-basis.md)

These were the last three obstacles at 40 bits. Each is a self-application. One even gives us the identity at zero. What rules them out is the geometry of the **first call to an unknown argument**.

Write $D=\lambda x.x\,x$, $E(t)=\lambda u.t$ with u fresh, $I=\lambda x.x$ and $K=\lambda x y.x$. Take $U=D\,X$. The ranks use the [closed BLC ordering](561-census.md).

| Rank | X | Missing output |
|---:|---|---|
| 119706375 | $\lambda m a.a\,(\lambda b.a\,b\,m)\,E(a)$ | I |
| 119724922 | $\lambda m a.a\,(\lambda b.a\,b\,E(m))\,a$ | I |
| 119737765 | $\lambda m.m\,(\lambda a b.a\,E(b)\,m\,b)$ | K |

~~~text
0100011010000001011000010111010111000110
0100011010000001011000010111010001111010
0100011010000110000001010111000110111010
~~~

Supply the Church input $C_n=\lambda f x.f^{[n]}x$, including zero. We use untyped β conversion, with no η. Evaluate the leftmost head by call-by-name, stopping at an exposed lambda or a rigid atom with any number of pending arguments. A rigid atom has no rewrite rules. If a term is convertible to an atom z, confluence and head standardization guarantee that the computation exposes z with **zero** pending arguments.

## A variable with no arguments

Start at the last contraction in a proposed head reduction of $H\,z$ to bare z. Here H initially contains no z. In a substitution machine this last contraction needs a lambda whose instantiated body is a single variable or the marker itself. A lambda never reduces inside its body before it is called. Substitution cannot turn an application or lambda node into a variable.

Look at all source lambdas with a single variable as their body. The identity binder is immediately suspect. If the variable comes from a surrounding binder, it has to have been instantiated by literally z for this to be the last step. Sometimes that code cannot even be entered in that case. If the path into the lambda enters an operand of $x\,A_1\cdots A_k$ with $k>0$ and x bound to z, the machine would have stopped at z with at least k arguments. No operand can be demanded from there. Track binding identities across all intervening lambdas.

For rank 119706375 the only bare body is inside $E(a)$. The operand belongs to an application headed by a. It has exactly this guard. Positive numerals contain no bare body. So $U\,C_n\,z$ cannot reach bare z when $n>0$. At zero the direct run stops at a lambda. This proves omission of I. The function `naked` checks all such sites in a single traversal.

## A theorem about the first encounter

For the other two sources we need a property that survives an arbitrary number of iterations. Take instances of all code subterms by closing their free variables with previously constructed terms, and close this collection under application. Include inert atoms and subterms of positive Church numerals. Call the resulting terms admissible. Environments are finite. This description keeps track of the **original syntax** of the lambda exposed by a head computation, even when substitution has made its body enormous.

Take an admissible H, a fresh rigid z and any finite suffix $L_1,\ldots,L_k$ containing no z. Consider two versions of the following property, one allowing arbitrary admissible suffixes and one requiring every suffix entry to be an eraser $E(V)$.

**Fast exposure.** Whenever $H\,z\,L_1\cdots L_k$ reaches head z, at least one of the following open reductions exists.

1. $H\,z\longrightarrow_h^* z\,A_1\cdots A_r$ for some $r\ge1$.
2. $k\ge1$ and $H\,z\,y\longrightarrow_h^* z\,A_1\cdots A_r$ for some $r\ge1$, with y a fresh atom.

In the second conclusion y is arbitrary, even in the eraser version. In both conclusions the head trace works until it reaches the indicated marker if arbitrary expressions replace the atoms. The arguments $A_i$ may contain those atoms. Thus the original call cannot reach z bare. In the first case it retains $r+k$ arguments and in the second $r+k-1$.

### Local tests on every binder

For every source binder $\lambda x.B$ require one of the following literal patterns. Names A and M stand for terms independent of x, possibly with other captured variables.

| Pattern for B | Reason |
|---|---|
| No x | No way to reach z |
| $x\,P_1\ldots P_r$ or $\lambda v.x\,P_1\ldots P_r$, $r\ge1$ | Already one of the two conclusions |
| $A\,x\,M_1\ldots M_j$ | Forward the request. In the eraser version all the $M_i$ must be erasers |
| $\lambda v.v\,P_1\ldots P_r$, $r\ge1$, x absent from all but possibly $P_1$ | Eraser version only. The first supplied eraser discards the sole possible source of z |
| $A\,E(x)\,M_1\ldots M_j\,T$, $j\ge1$, T either x or independent of x | Arbitrary-suffix version only. See the protected copy below |

All binders inside the displayed patterns are checked too. The numeral has its own rule. Passing these finite syntax tests suffices for fast exposure. No bound on n, the sizes of captured terms or the size of the trace appears in the theorem.

### Proof

Induct on the number of head contractions in a witnessing computation. Before consuming z, H has to expose a lambda. The lambda is an instance of a code site by the usual closure evaluator. Contracting it on z buys at least one step of strict descent for every recursive appeal.

The first two rows are immediate. In the forwarding case the remaining computation is on $A\,z$ with the fixed arguments followed by the original suffix. Apply the induction hypothesis. If a fixed argument is present it supplies any needed y in the second conclusion, leaving a head z with at least one argument already before the external suffix. If there are no fixed arguments, carry the conclusion back unchanged. In the eraser-only row, no suffix would leave a lambda, and a nonempty permitted suffix erases $P_1$. Neither can give z.

**The protected copy.** After binding x we have
$$
A\,(E(z))\,M_1\cdots M_j\,T
$$
before the external suffix. Temporarily replace just $E(z)$ by a fresh marker w. Until w is demanded there is no change in the trace.

If w is demanded, the prefix witnessing this is strictly shorter than the original computation. Apply the induction hypothesis to A with marked w and suffix beginning $M_1,\ldots,M_j,T$. The possible z in T is now a different inert atom. The open trace exposes w with at least one argument after consuming at most $M_1$. Therefore before using **any** of the external suffix the marker has at least two arguments, since T is still pending. Restoring $E(z)$ consumes one and leaves z with at least one. This is conclusion 1.

If w is never demanded, z must come from $T=x$. Replace $E(z)$ by a closed instance of that same eraser site with a z-free captured value, for example H. This does not change any step up to the head result. Now $A\,(E(H))\,M_1\cdots M_j$ is a z-free operator applied to z and the original suffix. Induction supplies one of the two open traces. In replay on the actual suffix this trace is the same deterministic prefix as before, so it did not demand the replaced eraser either. The original expression therefore has the same open trace with its own suspended arguments.

**Iteration.** An exposed $C_n$ itself satisfies the second form, since $C_n\,z\,y$ gives $z\,(z^{[n-1]}y)$ at positive n. The other binder site yields a body $F^{[n]}z$ with captured F. Mark the operand of the outer call, temporarily writing $F\,w$ for $F\,(F^{[n-1]}z)$. The outer call must expose w on the supplied suffix, since the only z comes from the marked operand. That prefix is strictly shorter than the original witness, so induction gives one of the two schemes for F.

In the first scheme each copy of F exposes its operand with at least one new argument. In the second scheme give the outer copy a fresh y. It exposes its operand with at least one pending argument. The next copy can use that first pending argument for its own y, again leaving at least one. The **same open trace** of F therefore works all the way to z, regardless of what the intermediate arguments contain. No independence of the intermediate stacks is assumed. The second scheme is used only if the original suffix was nonempty. This completes the induction.

## The two applications

At rank 119724922 the outer m of X is used only inside the first operand of a call headed by a. A supplied eraser for a drops it. The b binder forwards b to a with the eraser $E(m)$ as the extra argument. The other sites are direct or unused. Thus the eraser theorem applies. Use the empty suffix, which meets its hypothesis. The identity would expose z bare, which is impossible for positive n. The direct zero check stops at a lambda.

At rank 119737765 the b binder has exactly the protected form $a\,E(b)\,m\,b$. This is the arbitrary-suffix theorem. Apply it to the suffix containing one other fresh atom y. K would return bare z, whereas every successful exposure has at least one argument. At zero the actual head is z with one argument. Thus K is missing at every input. This source really does return I at zero, explaining why the first obstruction would fail.

The same protected-copy rule works with $a\,E(b)\,m\,a$ in place of $a\,E(b)\,m\,b$. It excludes rank 221848116 at 41 bits without requiring a second copy of b.

## Replay and scope

Run `python3 -B observe565.py` from the repository root. The [ledger](../results/choice565/decisions.csv) records the first successful method per source. Look for `bare`, `erasers` and `fast`. The [regression tests](../test_observe565.py) include the positive numeral restriction, the two distinct suffix conditions and an enumerator as a negative control.

The proofs exclude particular β-equivalence classes. They need no decision about whether a particular large input normalizes, and give no numerical growth bound. They are handwritten proofs with executable syntax checks and no Lean certificate.
