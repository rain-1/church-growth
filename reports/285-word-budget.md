# 285. A growth budget for three application algebras

The older [word procedure](169-words.md) bounds many programs by some fixed $F_{\omega^j}$. To compare them with [a 33-bit partial program](278-reset.md) above $F_{\omega^2+\omega}$, the unspecified j matters. Can the program loop over a succession of stronger maps *inside* the construction of the next stronger map? The new checker answers a useful special case by tracking just one Boolean during proof search.

Use full β-normalization without η. Write $M=C_n=\lambda f x.f^{[n]}x$, with brackets denoting iteration. A success is a literal numeral $C_k$. For every closed program accepted by [word_budget33.py](../word_budget33.py) there is a fixed positive integer r such that, for all sufficiently large n,

$$P M\longrightarrow_\beta^* C_k\quad\Longrightarrow\quad k<F_{\omega\cdot r}(n).$$

Use [the hierarchy of note 167](167-landmarks.md). This implies the same eventual upper bound on the maximum of all numerical answers through n, since the comparison row increases without bound. It also implies eventual strict defeat by the reset program since $F_{\omega^2}(n)=F_{\omega\cdot n}(n)$. There is no assumption of a cofinite domain.

## Three data representations

The checker tries three separate meanings of W. Each supports application and nonempty composition. It retains actual integers and finite trees in the mathematical interpretation, even though proof search only sees tags. Write $K a b=a$ and $I x=x$. Denote numerals with index at least two by N. All constructions can be interpreted up to βη-equivalence for this **conditional** conclusion.

### Shells

This extends [unused binder counters](21-layers.md). With $d,j\ge0$ and $A\in N\cup\{I\}$ store

$$K^{[d]}P_{A,j},\qquad P_{A,j}b=K^{[j]}(A b).$$

In particular I, every N, $K=P_{I,1}$ and $C_0=K I$ are available. Application of a wrapped operator discards one wrapper. Otherwise, to apply $P_{A,j}$ to v, calculate $A v$ and add j wrappers. A numeral $C_p$ fixes wrapped values and I, and exponentiates a numeral. For $l>0$,

$$C_p P_{B,l}=P_{B,pl}.$$

Indeed after the first call the current result is constant as a function of its next operand. Subsequent calls of B fix it and add l wrappers via the surrounding P.

In a composition, an outer constant discards the inner map and an inner constant leaves a constant whose payload uses ordinary application. When both outer depths d vanish,

$$
P_{A,j}\circ P_{B,l}=
\begin{cases}
 P_{B,j+l} & l>0,\\
 P_{A\circ B,j} & l=0.
\end{cases}
$$

Numeral composition multiplies indices and I is the unit. This proves closure by primitive recursive arithmetic. The checker reads a unary body as a chain of static shells and introduction of unused binders. For example, `000101011010000001011101100011010` is $\lambda m.m\,m\,(\lambda a b.a\,a\,(K b))\,m$. The step turns a into the composition of $a\,a$ with K, so an arbitrary positive number of steps stays inside this class.

### Right operands

Use a word of the [right-base letters](116-right.md) with I and N at height zero. At height i allow a letter $\lambda b.E$ with previously constructed lower words as parameters. Mark b by 2 and static words by 0. An application inherits the right mark and cannot have two children marked 2. Require root 2. A word has the maximum of its letter heights.

Application preserves the operand height and, at zero, its category I or N. Induct on the sorted pair of heights, largest first. In a single letter of height i acting on height j, every subtree of mark 2 has height j. Every subtree of mark 0 stays below i. Every application in the body therefore has a smaller pair, as at most one child has mark 2. The result has height j, so every subsequent letter in the word can use the same argument. The base case uses numeral arithmetic or repetition by concatenation. In particular supplying M once to any such word recovers a numeral. This works even for $\lambda b.b\,v\,b$ with arbitrary lower v.

### Marked words with composition letters

Combine the [marked letters](265-marked.md) and [composition words](125-words.md). I and N are letters at zero. At height i add constants with lower payloads and letters $\lambda b.E$ with lower static words. Mark b with 2 and the static words with 0. For a dependent application with right mark 2 require a static left side and give the result 2. Any other dependent application receives 1. Root 1 gives a new letter. Root 2 just applies a sequence of static words to b and represents their composition.

Also allow at i the letter $\lambda a b.u_1(u_2(\cdots(u_k b)))$, each u either a or a static word below i. For `000101100001100000011100111101010`, $\lambda m.m\,(\lambda a.a\,(\lambda b c.b\,(a\,c)))\,m$, the inner letter qualifies. On a word argument it returns a composition built by concatenating copies of that argument and the static words. This operation does not increase the maximum height.

As in note 265, at maximum height d first implement application on operands below d. Results stay below d. Constants, composition letters and numeral repetition have this property immediately. A marked body uses only the evaluator below d. Next handle arbitrary operands in increasing order of the operator height i. The three body marks 0, 1, 2 yield heights below i, below d and at most d respectively. A right mark 2 uses a lower static operator, already handled. Other right marks use the lower-operand routine. Scan letters in order. This proves closure and the important sharper statement that application to M reduces any positive height, including when a composition letter retains all copies of its argument.

Only in this mode may a word also act on a map g on W. Extend the [suspension argument](265-marked.md) to a sequence of g symbols and ordinary words. This represents a pending composition. A numeral repeats the sequence, a constant resets it and a composition letter concatenates it with other copies and static words. In a marked body, a static left operator on a suspension uses lower static height. A right side of mark 0 or 1 supplies actual data. To act on data, run a suspension by a scan of its entries, calling g or using ordinary word application. Thus mark 1 still returns data, and mark 2 permits a suspension. The final result acts on any word. Arbitrary shells would invalidate this rule, since wrapping a map need not produce a map taking shells to shells.

## Charging for data operations

Use the expanded representations with unary integer slots. For an increasing bound p at least $F_5$, let $D p(x)=p^{[x]}(x)$. A scan over an original input of length at most x, with a fixed number of calls of p per item, is bounded eventually by $D^{[2]}p$. Two calls of $Dp$ already give $x+p^{[x]}(x)$ calls of p. Maintain a running size maximum. Concatenation, duplication by a stored integer, payload extraction and fixed syntax manipulations are elementary. All letter templates here come from a fixed finite source. Payloads may grow arbitrarily.

For data of height at most d, the right-operand induction uses at most $(d+1)^2$ sorted pairs. To implement one pair, scan the original operator, performing a fixed number of calls on smaller pairs per letter. Likewise the marked-word induction uses at most $(d+1)(d+2)$ stages by the two passes above. Both therefore admit a common bound $F_{c(d+2)^2}$ for some fixed c, starting from $F_5$ and spending a fixed number of D transformations per stage. The estimates hold for arbitrary input sizes above a single threshold since the scan cost is uniform. Given size x, depth is at most x. For $z=F_\omega(x)>c(x+2)^2$, the bound at x is below $F_z(z)$. Thus $F_{\omega+1}$ suffices for data operations, including the additional height-many M probes and arithmetic readout after increasing the polynomial allowance if necessary. At zero height read the product of the numeral indices, ignoring I. For shells, either read an unwrapped numeral directly or inspect the other forms. A positive d gives an unused leading binder. At $d=0,j>0$ the second binder is unused. Neither can be βη-equivalent to a numeral of index at least two.

For the special marked action on g, choose p bounding both data operations and g. A fixed number of D steps on p suffices. Indeed the only recursive calls **on suspensions** descend through static operator subtrees of the original word. Each static occurrence is visited at most once in this descent, counting copies separately. Computed sequences may be enormous. They are only copied, concatenated, or executed on data by a scan using p. No g call returns a suspension. Thus one scan of static syntax with ordinary inner scans pays for the result on a fresh data argument.

## The Boolean that controls the bound

Run the syntax on M at $n\ge2$ with tags for N, W, their maps `AN` and `AW`, identity, constants, closures, powers and unknown. To certify a map, apply to a generic input of the indicated class and check the output. Every successful cached judgment is proved before use. Unknown means arbitrary and is useful only where ignored. The βη simplification $\lambda x.u\,x=u$ requires that x is absent from u.

A numeral on a map composes it by a counted loop on **data**. On a power it multiplies the multiplicity. For a power acting on an operand, try invariants N, W, AN or AW. A seed may enter an invariant after zero, one or two steps, since every such exponent is at least two. Require a symbolic step on an arbitrary member that stays in the invariant. Alternatively, forget the whole prefix and execute the last two steps on unknown. The search budget and recursion limits can only withhold proofs.

A loop whose state is AN or AW **disables both map invariants throughout the proof of its generic step**. In particular the conversion of the step output to a map must pass the same restriction. The seed can be constructed separately. Data loops remain available.

Here is the quantitative verification. Bound all captured data by x, and supplied routines on inputs of size at most $y\ge x$ by a common increasing p at least $F_{\omega+1}$. A recipe returning a map is charged for its action at each such y, with the construction itself included.

1. With map loops disabled, any fixed successful derivation costs at most $D^{[c]}p$ for a fixed finite c. This is induction in completion order. Static captures, composition, construction of data, application and the suspension action use the preceding bounds. Finite composition of subcalculations fits by increasing c, since $Dh\ge h^{[2]}$. A data loop uses a fixed earlier step with the same external p each time. If the count and starting data are at most $h(y)$ and the step is bounded by h, one more D on h evaluated at $h(y)$ pays for the loop. Two more D transformations at y suffice. The state between iterations contains only data, so temporary maps from a step cannot force a change to p on the next step.
2. With map loops enabled take the scale $P_j=F_{\omega\cdot j}$, $j\ge2$. Each fixed derivation, on inputs with supplied routines bounded by some $P_j$, fits in a later $P_l$ for a **fixed** l. Ordinary operations and data loops work as above, since $P_{j+1}(y)=(D^{[y]}P_j)(y)$. For a map loop first enlarge j to cover the seed, captures and count. At input bound y the count h is at most $P_j(y)$. By step 1 each update raises the whole map majorant by at most c applications of D, uniformly on future arguments of size at least y. Consequently $D^{[ch]}P_j$ suffices. Take $z=P_{j+1}(y)>cP_j(y)$ eventually. Its value at y is bounded by $(D^{[z]}P_j)(z)=P_{j+1}(z)<P_{j+2}(y)$. The number of enlargements is finite for a fixed derivation.
3. Charge initial M and the fixed program to a preliminary $P_2$ step. Try up to three further M operands before the W readout. If the original index was $k\ge2$, each application replaces k by $n^k\ge k$. Numerals of index at least two are already βη-normal, so confluence forces the readout. For zero and one the bound is trivial. This proves the claimed eventual comparison.

## Two short exceptions outside the algebras

Take $S x=x K x$ and $X=S^{[s]}$, $s\ge2$. Then $S K=K$ and $S X=K X$. But $Y=S(K X)$ reduces by head steps to $X(K X)=S^{[s-1]}Y$. Each S demands its operand with further arguments, so Y has no weak head normal form. Thus $S^{[r]}X$ diverges at weak head whenever $r\ge2$. This includes `000100011010011000010110000011010`, the self-application of $M S$. The conclusion transfers back through preliminary β reductions because a weak head lambda would survive reduction.

Change K in the step to $J x=x K$, obtaining $T x=x J x$. On $C_s$, $s\ge2$, the first T supplies s copies of K to $C_s$. Two copies reach $K^{[s]} K$ and the remaining $s-2$ leave $K^{[2]}K$. The next values are K, J, K, J, … by direct reduction. So $T^{[r]} C_s$ misses for $r\ge2$. This includes `000101100001011000011000001101010`. The checker permits any pure application trees of M as independent clocks r and s. In both tests we only need the lack of numerical answers on a tail. A match after external η contraction gives no assertion about the original weak head.

## Reproduction and limits

```python
from blc import parse
from word_budget33 import prove

cases = {
    "000101011010000001011101100011010": "shell",
    "000101100001100001011011010011010": "right",
    "000101100001100000011100111101010": "marked",
    "000100011010011000010110000011010": "feed-loop",
    "000101100001011000011000001101010": "feed-orbit",
    "000101100001100000010110110111010": None,
    "00010101011000000001010110111011010101010": None,
}
for bits, expected in cases.items():
    assert prove(parse(bits)) == expected
    assert prove(parse(bits), budget=0) in (None, "feed-loop", "feed-orbit")
```

These checks exercise dispatch and refusal. The ordinal estimates are hand proofs, separate from the finite checks. No bound on smallest comparison cutoff, proof length or number of β contractions follows.
