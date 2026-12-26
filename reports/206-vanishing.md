# The last numeral disappears

These two [41-bit holdouts](../results/race41.csv) put one more copy of a combinator into a self-application. One has a huge arithmetic prelude. The other produces an infinite supply of pairs whose product never changes. We use deterministic weak-head β-reduction, following the left spine without reducing under a lambda. Divergence at weak head implies the absence of a full β-normal form, refuting strict Church output.

## Rank 224120533 diverges at two

```text
01000110011010000001011101001100001101110
R a b = b a
F a b = a b (b (R a))
P     = (λx.x (x x)) F
```

Every R in these definitions is shorthand for the corresponding abstraction $R a=\lambda z.z a$. Let $M=C_2$ and $H=F F$. Put $V=M(R F)$ and $B=M(R H)$. Ordinary β-conversion gives

$$
P M=H M B=F M V B=M V (V(R M)) B
      =R M\,\underbrace{F\,F\,F\,F\,F\,F}_{6\ {\rm arguments}}\,B.
$$

Indeed each V appends two copies of F and there are three applications of V. The first four F arguments carry out a numerical calculation. The fifth uses its output as a repetition count. The sixth removes the very last numeral.

Write $X(a)=F a$. The [finite calculation](../strict_reversal.py) proves these prefix results, where superscripts in brackets denote composition.

| F arguments consumed | Result |
|---:|---|
| 1 | $X(M)$ |
| 2 | $X(X(X(R M)))$ |
| 3 | $(R M)^{[p]}$ |
| 4 | $C_q$ |

Both p and q are at least 60 and congruent to 16 modulo 60. The calculation uses tagged expressions $C_k$, $F$, $R(v)$ and $X(v)$, with positive composition powers on the last three. Its single-copy rules are

$$ F b=X(b),\qquad R(v)b=b v,\qquad X(v)b=(v b)(b(R v)). $$

A numeral of index k on a numeral of index j gives index $j^k$, and on an operator power multiplies its count by k. Represent values below 60 exactly and higher values by 60 plus their residue modulo 60. This respects multiplication and numerical exponentiation by the prime-power check in [note 190](190-clocks.md). Every exact loop runs to its count or repeats a state. Every inexact loop must demonstrate an abstract cycle starting by 60 with period dividing 60. Equal abstract states suffice because the next transition is valid for the whole represented class. The same reasoning applies to nested powers by induction on the finite successful evaluator derivation. No assumption of termination for arbitrary combinations of these tags is needed.

After two more arguments the term is $C_q F F B=F^{[q]}F B$. And $B$ is a composition of two copies of $R H$. To account for this last composition, start the argument grammar with F and $R v$, close under application, and allow the unary operation $B z=z H H$. Equivalently B is a special constant with that head rule. Every state with at least two pending arguments now continues forever.

* Exposing an application puts one more operand on the stack.
* Exposing $R v$ takes one argument and puts one back.
* Exposing B takes one and puts two back.
* Exposing F takes two and puts two back, preserving the grammar.

The administrative moves exposing applications are finite between genuine contractions. Since $q>0$, $F^{[q]}F B$ has an F with two arguments at the top. Therefore it has no weak-head normal form. All preparatory conversions are legitimate because existence of weak-head normal form is invariant under β-conversion, by confluence and head standardization. We make no prediction about how many head steps the arithmetic prelude needs.

## Rank 224126070 diverges at zero

```text
01000110011010000001010111010000110110110
G a b = a b (R b) a
Q     = (λx.x (x x)) G
```

If $a b$ reduces to G, then $G a b$ diverges. Indeed
$$ G a b\to^* a b (R b) a. $$
The new pair has product $(R b)a\to a b$. In the initial example $a=G G$, $b=Z=C_0$, the product **head-reduces** to G by
$$ G G Z\to^*G Z(R Z)G\to^*Z(R Z)(R(R Z))Z G
\to^* R(R Z)Z G\to^* Z(R Z)G\to^*G. $$
Thus each round consists of actual positive head reductions, preserving the old product behind one more reversal. Any extra stack also survives. This proves weak-head divergence for $Q Z$.

The [automatic rule](../strict_reversal.py) also accepts arbitrary closed a,b with a checked finite β-reduction of their product to G. To justify this even when the certificate reduces under binders, use the invariant $p\,a\,b$ where $p=_\beta G$ and $a b=_\beta G$. For two fresh variables $u,v$, the term $p\,u\,v$ has normal form $u\,v\,(R v)\,u$. Its weak-head observation is u with exactly three arguments β-convertible to $v,R v,u$. This follows by standardization and confluence since the variable head and its arity survive all internal contractions. Substitute $u=a,v=b$ in that finite head trace. The actual result is $a\,b'\,c\,d$ with $b'=_\beta b,\ c=_\beta R b,\ d=_\beta a$. Regroup the state as $(a b')\,c\,d$. Both $a b'$ and $c d$ are β-convertible to G. Each stage has a genuine head contraction since p is closed. This proves divergence while retaining the actual delayed operands.

## Replay

```sh
python3 -c 'from strict_reversal import *; print(enter(), prove(DROP), prove(SWAP))'
python3 -m unittest test_census41_finish
```

A single witness suffices for each rejection. These proofs do not classify the full domains.
