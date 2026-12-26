# Inferring what a self-application preserves

Rows 356 and 363 in [the ledger](../results/strict42-round4.csv) both compute $G G M$ at $M=C_n=\lambda f x.f^{[n]}x$, using these different definitions.

| Row | $G m a$ |
|---:|---|
| 356 | $m\,(m\,(K a)\,m\,a)\,a$ |
| 363 | $m\,(K a)\,m\,(m a)\,a$ |

**Both return literal Church numerals for every n.** Use full β-normalization without η, $K x y=x$ and brackets for composition powers. Verify zero and one directly. For the rest, write N for the class of numerals with index at least two.

## A property the checker can infer

A stack is $K^{[j]}C_p$ for $p\ge2$. Call a term a map if it takes every stack to a stack of at most the original depth. Every numeral in N is a map. It sends a numeral to a numeral and fixes every nonempty stack since any positive iteration of a constant function equals that constant function.

To check that G turns maps into maps, give m the label **map** and a the bound 0. A bound u denotes a stack of depth at most $j+u$, where j is the actual depth of a. Interpret syntax from the inside out, retaining all alternatives.

* An unused binder adds one to any stack bound. Refuse a map label under this rule.
* A map applied to a stack preserves its bound. Refuse a map applied to another map.
* For a stack of bound u applied to an argument with label v, keep both $\max(0,u-1)$ and v. A positive depth discards the argument and drops one wrapper. At zero the numeral preserves the argument's bound, or iterates an argument that is itself a map. Finite composition preserves the map property.

Require only 0 at the root. This is a structural induction with a parameter j that never has to be enumerated. For example $m(K a)$ has bound 1. Applying that to m gives alternatives 0 and map. Applying either to a gives only 0. This proves the inner call of row 356 and the same sequence of labels works in row 363.

[The prover](../map_round42.py) tries closed subterms as G. It unfolds a literal self-application by β and folds applications on known classes. A numeral on G or on another map transformer gives a map transformer. A transformer on a map gives a map. A numeral on a map also gives a map. A map on N gives N, because depth zero cannot fall further. An unused binder supplied to a numeral survives intact. The implementation retains the numerical label whenever both operands are numerical.

## What happens to the two programs?

In both cases $G(K M)G=M G$. For 356 the outer constant discards the entire inner call. For 363 the expression becomes $M(K M)M G=M G$. Thus

$$
\begin{aligned}
356&:\quad G G M=G\,(M G M)\,M,\\
363&:\quad G G M=M G\,(G M)\,M.
\end{aligned}
$$

Both equal $(G^{[n+1]}M)M$. They start with a map, repeatedly build new maps and finally give one of them a stack with no wrappers. This proves the claim without computing a single output index.

## Three copies

Row 382 uses $(G G G)M$ with $G m a=m^{[q]}(m(K a)a)$ and $q=2$. Any fixed $q\ge1$ works for $n\ge2$. First $G(K x)=K x$ and $G G b=G^{[q]}b$. Also $G C_p$ sends a to $C_p^{[q]}a$, so it is the numeral of index $p^q$ by expanding under the binder. Thus $T=G G$ sends N to N and fixes every $K x$.

If T has both properties then $G T$ has them too. For a numerical a the inner $T(K a)a$ is a, and the remaining T actions preserve N. For $a=K x$ the same inner cancellation leaves $K x$, which every further action fixes. Finally $G G G=G^{[q-1]}(G G)$. The matcher uses this separate induction and checks the prefix directly.

Run `python3 -m unittest test_round4_42` and `python3 census42_round4.py --transfer`. The inference loses correlations between alternatives and can reject a valid map. Exhausting the unfolding budget leaves the program open.
