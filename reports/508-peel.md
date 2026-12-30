# 508. A compiler under a binder, and two stacks that explain themselves

[peel508.py](../peel508.py) proves a computable upper bound on the running numerical record of each accepted program. Use [the convention of note 501](501-round.md). Supply $M=C_n=\lambda f x.f^{[n]}x$ to the program and use full normal-order β reduction. Only a literal $C_k$ scores k. Our proof works for $n\ge4$. The finitely many earlier hits can be absorbed in a constant. A conditional bound on successful indices suffices even if termination itself is unknown.

## The program that explodes, then loops

Rank **30063474** at 38 bits is `00010110000101100000010111010101100010`. Write

$$
G x y=x\,y\,y,\qquad A a=a\,G\,M,\qquad P M=M\,A\,I .
$$

Write $u[v]_j$ for u with j successive copies of v applied on the right, and $G^{[j]}$ for j-fold iteration. For $j\ge1$ two identities explain the whole domain.

$$
(G^{[j]}u)\,y=(u\,y)[y]_j,\qquad
(G^{[j]}G)\,y=y[y]_{j+1}.
$$

The first follows by appending one y at each step. The second follows by expanding G. The first iterate of A at I gives $G\,M$. For $n\ge2$ the second gives

$$
M\,G\,G\,M = M[M]_{n+1} = C_T,\qquad T=n\uparrow\uparrow(n+2).
$$

Indeed $C_p C_q=C_{q^p}$ for positive p,q. At n=2 this is **65,536**. At n=3 the third iterate gives $G^{[T]}M$, whose exact normal form is

$$
\lambda y.\big(y(y(y\,y))\big)[y]_{T-1}.
$$

An enormous miss. At $n\ge4$ the fourth iterate begins with $(M\,G)[G]_T$ before the final M. Already $M\,G\,G\,G$ expands to a head $G\,G\,G$ with extra arguments. Two weak-head steps give the very same head again. More iterations of A merely supply further arguments. Thus P genuinely diverges in weak head from four onward. The two early outputs are I and $\lambda y.y\,y$. **Two is the only successful input.**

The prover stores $G^{[j]}C_p$ for $p\ge4$ in two classes, $j=1$ and $j\ge2$. On G the first returns $\lambda y.y[y]_{p+1}$, the second reaches the loop. The repeated-variable class $\lambda y.y[y]_r$ with $r\ge2$ also loops on G. Each of the three classes yields another numeral on a numeral of index at least four. These are enough transitions to discover the fourth-iterate trap without constructing T.

## A stack that eats its own prefix

Write $K a b=a$ and $T_i z=z[K z]_i$. Thus $T_0=I$. For any $i\ge0$ and $j>0$,

$$T_i\,T_j=T_j.$$

Indeed $T_j(K^{[c]}T_j)=T_j$ for $1\le c\le j$. The c wrappers eat c operands, leaving $T_j[K^{[c+1]}T_j]_{j-c}$. Descend from $c=j$ to one. Now each operand appended by $T_i$ cancels. In particular with $F a=a(\lambda b.a\,b\,(K b))$ we have $F T_i=T_{i+1}$. The double action $a\mapsto a(F a)$ has exactly the same transition.

| 38-bit rank | Program on M | Consequence for positive n |
|---:|---|---|
| 22235532 | $M(M\,F\,I)$ | $M\,T_n$, a miss |
| 30045384 | $M\,(\lambda a.a(F a))\,I$ | $T_n$, a miss |
| 32954049 | $M\,F\,I\,M$ | M at even n, $K M$ at odd n |

For the first row, expanding the n successive actions of $T_n$ on a bound variable leaves a neutral body under exactly one binder. For the last, $T_n M=M[K M]_n$. The first copy yields $K M$ since positive iteration fixes a constant function. The next restores M. In general the class Z of $K^{[c]}C_p$ for $c\ge0,p\ge4$ is closed under application and under all $T_i$. This gives the prover a numerical probe of the stack class without testing the parity of the depth.

## Synthesizing a fresh word at every application

This handles most of the new successes. [Note 285](285-word-budget.md) allowed a letter to concatenate copies of its input with fixed words. We can now manufacture new letters carrying computed parameters. For example, rank **32113302** is $\lambda m.m\,(\lambda a.a\,(\lambda b c.b\,c\,(b\,a)))\,m$. For a fixed a, the inner operator compiles b into the composition of b followed by $\lambda z.z\,(b\,a)$. Its payload $b\,a$ can change at every iteration.

Use finite nonempty compositions called words W. The height is the maximum letter height. At zero allow I and numerals of index at least four. At positive height i allow constants with payload below i and the ordinary marked letters of [note 265](265-marked.md). For $\lambda x.E$ give maximal static subterms independent of x mark 0 if they are words below i. Give x mark 2. At dependent applications a right mark 2 requires static left side and produces 2. Otherwise produce 1. Reject unhandled syntax. Root 1 gives a letter, root 2 just gives a composition of static words or I.

At $i\ge2$ also allow the following **compiler** $\lambda x y.E$ with static words independent of both binders below $i-1$. Mark y-independent expressions in x as above. Call any marked expression available, and marks 0 and 1 low. Compile E as a function of y by any of these rules.

1. Use ordinary marking in y with low expressions as static words. This includes constants.
2. If u is available and v compiles, compile $u\,v$ by composing u after the compiled v.
3. If u is low and v compiles, compile $v\,u$ by composing the fresh ordinary letter $\lambda z.z\,u$ after the compiled v.

**Height lemma.** Application of a word of height i to one of height j computes a word of height at most $\max(i-1,j)$. All representations here are effective up to βη, which suffices for the conditional bound.

Induct on $d=\max(i,j)$. At zero use numeral repetition by composition and identity. First handle operands below d. Results stay below d. For an ordinary letter use the evaluator at $d-1$ on each application in the body. For a compiler the static words have height at most $d-2$. Outer marks 0 and 1 yield words of height at most $d-2$, and mark 2 at most $d-1$. Indeed a right mark 0 or 1 allows the sharper induction bound even with left height $d-1$. Consequently forming a fresh letter over low parameters costs at most $d-1$. Compositions cost no extra height. Scan as many letters as needed, retaining the bound.

Next handle operands at height d in increasing order of operator height i. Static words lie below i. A right mark 2 uses a lower static operator already handled. A right mark 0 or 1 uses the below-d operand case. Thus in either ordinary or compiler marking, mark 1 gives height below d and mark 2 at most d. Fresh letters now cost at most d. If an intermediate result drops below d use the preceding case again. This completes the induction.

**Higher-order action.** A map is any effective operation W to W realized by the corresponding λ-term. Every word can also act on a map g and produce a map. As in [265](265-marked.md), keep a pending composition of words and copies of g. To apply it to data, scan the finite sequence. A numeral repeats the sequence and a constant resets it. For ordinary marking on a pending sequence, mark 2 may be pending, since application of a static operator to a pending argument recurses at lower operator height. Marks 0 and 1 supply actual data since their right arguments, when present, are data. The compiler can therefore construct all its fresh letters from data. Available compositions can still be pending, handled by concatenation. This proves the action by induction on letter height, with no growth assumption on g beyond effective totality on words.

## Search and readout

The abstract interpreter tracks words, maps, numerals of index at least four, maps preserving those numerals, the two stacks above and closures with captured environments. It also tracks positive powers of arbitrary operators with exponent at least four. A numeral builds such a power, nested powers multiply counts, and powers of a constant function equal that function. Powers can be applied by taking up to four concrete abstract steps and finding a class containing the current result which the step preserves. To establish preservation the checker runs the step on the entire class, with no equality assumptions about repeated abstract values. A finite derivation gives an effective construction by repeating its preservation recipe the actual number of remaining times. Search failure or exhaustion of the budget proves nothing.

The checker may supply up to four extra copies of M. Once in W, keep supplying M until the height falls to zero. There the result is I or a numeral with computable index. A stack can first be sent to Z by M, then unwrapped by further probes. The copy classes give numerals after at most two probes. A divergent head precludes a numerical hit. If the original result was literally $C_k$ with $k\ge2$, each probe would change its index to $n^k\ge k$. Distinct such numerals are βη-distinct and distinct from I. Confluence thus bounds k by the computed final index, allowing one for small hits. This reasoning never converts an η-equivalence to a claim of literal success. A `clone` label can arise after extra probes or up to βη. It rules out a large score, leaving weak-head termination of the original application undecided. For example $\lambda m z.P\,m\,z$ for the program above has a weak head on every input. The direct loop proof applies to P itself.

## Reproduction

The following counts are independent successes on [the archived pools](../results/round501/). They can overlap other methods. At 38 bits disabling the compiler leaves exactly four of the 28 successes. Disabling both stack rules leaves the complementary 24.

| Bits | 38 | 39 | 40 | 41 |
|---|---:|---:|---:|---:|
| Accepted | 28 | 182 | 470 | 865 |

```sh
python3 -m unittest test_peel508
python3 - <<'PY'
import csv, blc, peel508
for bits in range(38,42):
    with open(f"results/round501/open{bits}.csv") as f:
        print(bits, sum(bool(peel508.prove(blc.parse(row["program"])))
                        for row in csv.DictReader(f)))
PY
```
