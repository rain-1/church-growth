# 336. Input seven terminates

**Theorem.** Under full β-normalization without η, $D\,C_7$ has a positive literal Church numeral as its normal form.

~~~text
H g a b y = y g g a b y
D m       = m H m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

There are now two different ways to incur a debt. A split can put the low reserve at the first new node. A payment from an older sibling can move it to the second. **Even after that payment, the second node may owe money to its own children.** The three-edge reserve from [note 335](335-reserves.md) deals with this last case.

## Exact scope

Write $C_n=\lambda f x.f^{[n]}x$. For any positive indices $n_0,\ldots,n_4$ let

$$
X_{p,0}=C_{n_p},\qquad
X_{p,h+1}=\lambda a b y.\ y\,X_{p+1,h}\,X_{p,h}\,a\,b\,y,
$$

wrapping phases modulo five. We prove the claim for $X_{0,7}\,C_{n_4}\,C_{n_3}\,C_{n_2}$ with the initial path $0007$. The tree proof also allows additional zero leaves attached to that path and any positive finite number of copies at each repetition.

Use the [tree semantics](319-phase.md) in which an application appends its operator to the operand and the rightmost leaf acts. Phase at depth d is $(d-3)\bmod 5$. At zero delete the leaf and repeat its residual parent as siblings. At depth one save the numeral application and delete just the leaf. At positive a, replace the leaf by two nodes of label $a-1$ over a copy of the third ancestor stripped of its last child. This moves the copy five edges down. The first three layers stay zero, and phase p has label bound $7-p$.

## What must be protected

Use the [simulation lemma](335-reserves.md#the-simulation). A phase-4, 0 or 1 position has outer paint G and inner paint R with $G\ge R$. Other positions have a single paint. The price is 16 times a [rank](../results/hydra-seven.csv) depending on the phase and the last four raw labels including the node. We call $G>R$ a gap. At a positive head spend the minimum B through that head's outer paint and both paints of its two most recent ancestors. A gap can be born only at a positive decreased label and has $R=B-1$. A copy starting exactly at a gap resets the pair equal. Earlier subtrees can only have their paints raised to a common floor, which can close gaps but cannot create one.

For $p=4$ or $0$ use these path letters throughout. They indicate occurrences, so there can be other children at every step.

| Phase relative to p | 0 | 1 | 2 | 3 | 4 | 0 | 1 | 2 |
|---|---|---|---|---|---|---|---|---|
| Letter | q | z | v | u | w | x | y | a |

The potential problem is a gap at x. A positive a in a later branch under w reads the trimmed w. The copy may give a child y of the gap a new price

$$
16P(p+1,a-1,w,x,y).
$$

It suffices that R at x, less the inheritance deduction $7-((p+1)\bmod5)-y$, covers this price whenever y is marked. There are at most two such labels, 1 and 2 at phase 0, or 1 at phase 1. We can ignore a gap with no positive child. A child label cannot become positive from zero while the gap survives. Phase-1 gaps have no marked children.

We will buy a **ceiling K** at birth. For $0\le i<K$ require the displayed rank with $a-1=i$ to be strictly below the birth budget divided by 16, with enough slack for the deduction. In the proof each charge either lies a full rank below a paid rank, or comes under the separate payment of 592. Thus $R=B-1$ suffices. No surviving gap loses paint.

## A ceiling that survives copying

Use the following conditions when K is below the full phase bound for a. All the gaps needing these conditions have $1\le x\le2$ and $K\ge1$.

1. $v\le K$. In the gap and every x to its right under w, the x and its children y are at most the gap's label. Their children a are at most K.
2. In w and every later w under u, **all** x are at most $K+2$ and their y are at most $K+1$. This includes the x's *before* the gap.
3. If w is positive, $q\le K+2$ and $z\le K+1$. In u and every later u under v, **every** x below their w children is at most $K+2$.

These conditions persist. We give the cases since the extra level in condition 3 matters at seven. Siblings are ordered by nonincreasing raw label, except that an isolated zero leaf can precede a positive child of a phase-4 zero. This holds initially. Decrement acts on the last sibling, new interior nodes are unary, copied lists are prefixes and zero repeats a residual unchanged. The exception only accommodates extra numerical arguments.

* Repetition can expose any earlier x in a later copy of w, or any earlier w in a later copy of u. Conditions 2 and 3 include precisely those lists. Repetition below the tracked positions preserves all upper bounds.
* In the right family of condition 1 a decrease of x supplies a new y at most one, with new $a=v$. A decrease of y supplies a new a at most one. Decreasing a preserves its bound. Elsewhere in condition 2 a decrease of x supplies $y\le K+1$.
* A later w that fires must have been positive, hence the tracked w is positive too. It supplies $y=z$ and $x=w_{\rm old}-1$. At $p=0$ the w bound is three, at $p=4$ it is four, so this x is at most three. A later u firing in condition 3 imports $x=q$. Firing w there again gives x at most three. Deeper moves preserve the indicated bounds.
* If a reads w with the gap, it acts strictly to its right. In the copy the new $v=u=a-1$ and the new $q,z$ are the old x and y of the trigger branch. The copied w has no later w there. Condition 2 bounds its entire list.
* If y reads u, the trigger comes from a later w. The new $z=v=y-1$ and the new q is the trigger's x, covered by condition 2. There is only one new u and its list is a prefix.
* If x reads v, the trigger comes from a later u. For positive w, condition 3 gives $x\le K+2$, so both new $q=z=x-1$ fit. For zero w there is no condition on q or z. Copying z by a w trigger gives a new q at most three. Copying q or higher cannot change these labels.

The original ancestors cannot fire while carrying the gap. These cases are exhaustive. Thus every later a that reads the gap is at most K. If K is already the full bound, there is nothing to maintain.

## Two family payments

We now prove the hypotheses needed **at birth**. We use the same letters for the window before a phase-p activation at x. For the payment estimates assume $v\le1$. Write F for the largest child of v, including the current u. For the small heads that can make a troublesome direct gap, let $C(F)$ be the highest possible new price of a child F in the copy of v. Divide by 16 to read these ranks.

| p | v | F = 0 | 1 | 2 | 3 | 4 | 5 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 0 | 0 | 10 | 16 | 24 | 30 | 37 |
| 4 | 1 | 0 | 11 | 20 | 25 | 31 | 38 |
| 0 | 0 | 0 | 3 | 6 | 19 | 29 | — |
| 0 | 1 | 0 | 13 | 21 | 29 | 30 | — |

The defining maximum is over $16P(p+3,l,l,v,F)$ for $l=1,2$ at p = 4 and $l=1$ at p = 0. Each row is strictly increasing.

### Payment I. While the older family is visible

Let Z be the largest child of q. Suppose $F>0$ and at least one of the following holds.

$$
z\ge3,\qquad q\ge2\ \text{and}\ Z\ge3,\qquad q\ge4 .
$$

Then **both** paints at z and v are at least $C(F)+1+F$, and each u has at least $C(F)+1+u$. The u phase is single in both applications.

Here are all births of the condition.

* Firing z to create $z=v\le1$ leaves $u=F$ the only child. The hypothesis requires $q\ge2$. The old trigger has price $16P(p+1,F,j,q,v+1)$ for some j. The table puts this minus one at least at $C(F)+1+F$. Both new chain nodes and the retained u keep that much.
* Firing v to make $v\le1$ gives $F\le v$, so $F=v=1$. Here $q\ge2$ or $z\ge3$. The checked inequality is $16P(p+2,j,q,z,2)-1\ge C(1)+2$. The old z also covered the trigger.
* Copying v as the trimmed root makes $q=z$ with z the only child. The condition requires $q=z\ge3$, possible only at p = 0. The trigger had label $q+1\ge4$. For every j and k the table checks $16P(0,v,j,k,q+1)-1\ge C(F)+1+F$. The new z and inner v get at least this much. Each copied u already has at least B or is raised to at least $B-1$.
* Copying z as the trimmed root creates a single z under a new q at most three. The condition then implies $z\ge3$ and already held. A copy starting at q or higher can only trim the family or preserve it. Copies of u as root were included in the first case.

While the condition holds, any activation of u spends at least $C(F)+1+u$ through z and v. The decreased u retains the required amount. When F drops the requirement only weakens. A zero creates no larger maximum. Other interior moves cannot lower these paints. This proves Payment I.

### Payment II. After those ancestors have gone

For any v, when $u<F$, every child w of that u satisfies $w\le u$. Indeed the first way to obtain a smaller sibling is to decrement a u, making $w=u$ its single child. Resetting u as the copied root would leave it the only child. Copying w as root makes its new u the only child as well. Repetition, pruning a last branch and subsequent decrements preserve the claim.

For such a younger u with $v\le1$, its paint is **strictly above** $C(F)$ if anywhere below it there is

* a path through w to $x\ge2$ with a child $y\ge3$, or
* at p = 0, a path through w to $x\ge4$ even with no child.

When u is decreased, the new x is q and every y under it is an earlier child of q. Either condition therefore invokes Payment I **before** the decrease. The new u retains strictly more than $C(F)$ even if F drops. If w itself fires, the new x is at most three, and a large y would be the old z. Payment I then already applies. If x itself fires, it can create $y\ge3$ only from an old x at least four, possible only at p = 0 and covered by the second condition. A decrease of y cannot create the first large y. Copies starting at u or w make u the only child, copies starting at v or higher keep the old payment, and repetitions preserve it. This proves Payment II.

## Direct gaps

Write d for the active label at x before a split. The new gap label is $l=d-1$. A direct gap here requires $d\ge2$ and at least one new child price in the copy of v at least B. Otherwise we slide. In particular $F>0$. By [note 335](335-reserves.md#the-simulation), **u has paint B**.

Buy the following ceiling using the trigger rank. Start with $\max(v,u+1,w+1)$. At p = 4 include 5 in the maximum when $v\ge2$. At p = 0 include 4 when $v\ge2$ and use 5 outright if $d\ge3$. The table checks all 6,642 direct comparisons

$$
P(p+1,i,w,l,g)<P(p,v,u,w,d)
$$

for $0\le i<K$ and every marked $g\le l$. The new chain $l,l,v$ gives condition 1. There are no later x, w or u at birth.

**Small K.** Suppose $K<5$ at p = 4 or $K<4$ at p = 0. Then $v\le1$. If $F=u$, all earlier siblings have that same label. The 60 equal-sibling checks put their new prices strictly below the trigger price, contradicting a direct gap. Thus $F>u$ and $w\le u$.

An x at least four anywhere below u would invoke Payment II at p = 0 and is impossible at p = 4. Every earlier x under this w either has label at least d or is an isolated zero leaf. If any carries $y\ge3$, Payment II applies again. In both cases $B>C(F)$, contradicting a direct gap. This proves condition 2 and the x part of condition 3. If w is positive, $z\ge3$ or $q\ge4$ invokes Payment I, again impossible. This establishes all three conditions even at $K=1$.

**K = 5 at p = 4.** A seven cannot be produced by decrement, and any surviving seven has only zero descendants. No phase-4 label at least two can have a child seven. Such a pair could only be introduced by decrementing a phase-3 head and importing a seven from above that positive head, which the first observation excludes. Thus the earlier y are at most six. For positive w the external z cannot be seven either. All x and q have the smaller phase-four bound. This suffices.

**K = 4 at p = 0.** If the paint at u is at least $T=592$, the table pays every phase-1 cost with parent 1 and child 1. Take the full ceiling five instead. Otherwise no x at least six can occur anywhere below u at distance two, by the price of x. An older x under w is at least two or is an isolated zero. If any older x has a child y of six, the **second** three-edge payment of note 335 gives u at least T. Thus every such y is at most five. It would be wrong just to infer $y\le5$ from $x\le5$. A phase-4 activation at three can bring a six under a two.

For positive w a high z is excluded by the price of w. Also $u>0$ since $F>0$ and a smaller u would have $w\le u$, a sibling fact valid for any v. A high q is excluded by the price of u. Here high means at least six. These are among the 826 senior inequalities of note 335. This proves conditions 2 and 3.

## Gaps after sliding

The only slide with a further obligation is from phase 4 to phase 0. Before the move use the phase-4 letters. The new first label is $l=d-1\le2$ and the gap is at the **second** l. Its only child has label v. If $v=0$ there is nothing to pay. For $v\ge2$ all five trigger labels fit under the trigger price. At $v=1$ the following ranks apply.

| l | Trigger 1 | 2 | 3 | 4 | 5 |
|---:|---:|---:|---:|---:|---:|
| 1 | 4 | 4 | 7 | 21 | 31 |
| 2 | 8 | 8 | 8 | 27 | 32 |

The trigger at birth pays the first three. For every retained f of label four or five, the slide required its new price $16P(2,l,l,1,f)$ to be below B. The table checks that this pays all trigger labels through f. For $u\ge4$ the verifier separately checks that the trigger at birth covers the first u entries. If u has paint at least T the entire row is paid.

Use the full ceiling if already paid. Otherwise take $K=\max(3,F)$, either three or four, enough for u and every retained f. Re-index the path for the phase-0 gap. The new $q,z,v,u,w,x,y$ are respectively the **old** $z,v,u,w$ followed by $l,l,1$. The a's are the retained f. The high-family payment of note 335 excludes old $z\ge6$ because the old u has paint $B<T$. The three-edge payment excludes an old y of six or more under any older x at least two in the old w. Those older x all had label at least d. Consequently all phase-0 labels two edges below the old w are at most five. These are precisely the external q and the list in condition 3, with bound $K+2\ge5$. Condition 2 concerns only the single new branch under the first l. This proves the remaining test.

## Consequences and checks

The initial path, including any extra zero leaves at its four positions, satisfies the invariants with the initial paints of [the compiler](../hydra_seven.py). Any initially out-of-order sibling list starts with isolated numerical leaves under a phase-4 zero. The senior payment is installed initially and there is no gap or younger branch requiring credit. Hence every raw move compiles to a nonempty finite descent. An infinite run would contradict [well-foundedness](330-guard.md#a-terminating-game-with-room-to-rebuild). Restoring saved applications uses $C_k C_m=C_{m^k}$ for positive indices and gives a literal positive numeral.

The [same six cores as at input six](334-six.md#why-copies-of-6-are-safe) have just these extra leaves, a changed positive seed or one final numerical application. The same marked-path reasoning therefore advances 2,684,605 programs through seven. Here the count is by syntax through 100 bits in the marked grammar. A single initial input leaf supplies height seven, the input-only arguments collapse to positive numerals, and applications after saturation preserve a positive numerical answer. This leaves input eight and positive totality open.

**How large is a single waiting family?** Termination discharges the hypothesis of [the wave bound](326-wave.md#a-growing-lower-bound-beyond-five). On each of the six smallest programs at seven it gives a depth-44 frame with at least

$$
N=6\cdot 7^7\cdot 7^{7^7}=4{,}941{,}258\cdot7^{823{,}543}
$$

earlier children. The integer N has **695,982 digits** and starts with 1857825808030860. The output index is at least $E^{[46]}(N)$ for $E(x)=7^x$. Indeed the waiting lemma lets the height-five pattern run as a subsequence with seven copies at each repetition. Keeping just the indicated children, lowering labels to zero and indices to seven gives $E(E(N))$ at the frame and another 44 exponentiations on the way out. This is a lower bound. We did not construct that tree or the final numeral.

~~~sh
python3 - <<'PY'
import hydra_wave as wave
assert wave.prefix(7) == wave.start(7)
a = wave.counts(7, 7)
assert a.copies == 4941258 * 7**823543
for m in (a.copies, 30+a.full):
    digits = int(m.bit_length()*0.30103)+1
    while 10**(digits-1) > m:
        digits -= 1
    assert 10**(digits-1) <= m < 10**digits
    print(digits, m//10**(digits-16))
PY
python3 hydra_seven.py
python3 hydra_frontier.py
python3 -m unittest test_hydra_seven test_hydra_six test_hydra_guard test_hydra_reserve
~~~

[Prover](../hydra_seven.py) · [CSV](../results/hydra-seven.csv) · [Regression tests](../test_hydra_seven.py)

The tests replay 32 steps for each of the 32 repetition supports, and 36 steps on each of the six initial shapes at common multiplicity seven. Two controlled tests force a read of an earlier gap with ceiling one. Other tests exercise both payments and the three-edge suffix case. Of 5,000 generated trees, 2,298 met the starting conditions and supplied 9,192 checked moves. No in-run failure is filtered out. These checks do not execute the full run. The theorem uses handwritten induction with executable finite checks. No Lean proof is claimed.
