# An 87-bit identity whose uniform weak-head termination escapes PA

A huge numeral can hide most of its work under two lambdas. Can we force that work out into the lazy evaluator? Yes. Two more arguments suffice.

Let P be the [77-bit self-copy program](183-copy.md), $I=\lambda z.z$, and take

$$ A=\lambda n.P\,n\,I\,n. $$

Inline P and contract its outer redex in the source. The program is 87 bits.

```text
000101010101011000000101110000001111000010111101011001101000001000000101110101010001010
```

**Claims.** On every input $C_n=\lambda f x.f^n x$, the full β-normal form is $C_n$. Under deterministic call-by-name evaluation, count contractions along the left spine and stop at the first exposed lambda. Even this weak-head cost eventually exceeds the ordinary base-two Goodstein length on n. With the usual arithmetic encoding of the evaluator, Peano arithmetic cannot prove that the weak-head evaluation halts on all Church inputs. These claims concern the displayed spelling. An implementation which replaces the function by I using its extensional behavior can be very fast.

## A cost identity for any numeral

Suppose a closed M has literal β-normal form $C_k$. For distinct fresh variables f and x, run the following observer on $M\,f\,x$.

1. Contract the left spine to a variable head. Charge one unit to h per β contraction.
2. On $f\,u$ charge one unit to c, discard the f and continue with u.
3. On x stop.

**Lemma.** The observer finishes with $c=k$. For every closed argument V already at weak head, the ordinary weak-head cost of $M\,I\,V$ is exactly $h+k$.

By confluence $M\,f\,x$ has normal form $f^k x$. Head standardization therefore reaches the variable x for $k=0$ or f with exactly one argument for $k>0$. A variable head and its arity survive all internal contractions. In the latter case its operand has normal form $f^{k-1}x$. Induction proves the first assertion. This argument also works if the initial head appears before a single contraction.

Every head contraction before the variable appears commutes with the substitution $f:=I,\ x:=V$. On reaching $f\,u$ the substituted evaluator has exactly one more head redex, $I\,u'$, whose contraction yields the substituted operand. On reaching x the result V is already at weak head. This proves the exact cost formula without a sharing assumption. It counts β contractions, excluding variable lookup, allocation and machine overhead. The observer tests the result on two arguments only. A successful observation by itself cannot certify literal numeral shape.

## Applying the lemma

Let $p(n)$ be P's output index. In the inlined A, after supplying the input the expression is exactly $(P C_n) I C_n$ with the first contraction of $P C_n$ already performed. The outermost contraction of $A C_n$ costs that one step instead. Hence the lemma for $M=P C_n$ gives a cost at least $p(n)$. And $C_{p(n)} I C_n$ reduces to $C_n$ by β, including when $p(n)=0$. This proves both full identity and weak-head termination.

[Note 183](183-copy.md) gives $p(n)>E(n-2)$ on the tail, where $E(n)=F_{\varepsilon_0}(n)$ with the height convention of [note 182](182-epsilon.md). By [the Goodstein comparison](184-goodstein.md), this dominates the base-two length $\ell_2(n)$ eventually. In particular a constant shift in the input has no effect on the following independence argument.

Assume PA proves that for every n the specified deterministic weak-head evaluator halts on $A C_n$. Its step relation and finite runs have primitive recursive encodings. Searching for the first halting time would then give a PA-provably total program computing the weak-head cost. Use that time as the budget for a base-two Goodstein simulation, returning a default if the budget runs out. Correct the finitely many early inputs by a finite table. PA can prove this combined procedure total. Externally we have proved that its numerical function is exactly $\ell_2$. This contradicts the extensional result about PA-provably recursive functions used in [note 184](184-goodstein.md), from [Cichoń's reduction and the proof-theoretic classification](https://plato.stanford.edu/entries/proof-theory/appendix-e.html). The argument needs no PA proof of the lower bound. It also makes no claim that any fixed call is independent of PA.

This exemplifies three different measurements. The extensional answer has index n. The normal form has only $5n+6$ bits. The particular reduction strategy has a uniform termination question beyond PA. The argument does not imply the same cost for other strategies, including graph reduction.

## Independent finite checks

[The observer](../epsilon_cost.py) is a closure machine. Its cost predictions were checked against the repository's separate substitution-based [weak-head interpreter](../blc.py). For a tractable example use the original 79-bit P from [Tromp](https://github.com/tromp/AIT/blob/c134cf1a737b4711ea515e2500d9bcac54ea5d3e/fast_growing_and_conjectures/E0.lam) in place of the faster self-copy update.

| Input | h | k | Predicted and observed cost |
|---:|---:|---:|---:|
| 0 | 7 | 0 | 7 |
| 1 | 14 | 1 | 15 |
| 2 | 996 | 256 | 1,252 |

```sh
python3 epsilon_cost.py
python3 -m unittest test_epsilon.CostTests
```

The tests include erasure of a divergent subterm, direct numerals, boundary inputs of the accelerated examples and a refusal on timeout. They do not measure huge calls. The cost identity, asymptotics and unprovability are mathematical arguments.
