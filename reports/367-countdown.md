# 367. A countdown hidden in a permutation

For the smallest swap with one copy the answer is always defined. Only input one returns a Church numeral. This gives a concrete test of what we lose by restricting the growth question to numeral-valued programs.

~~~text
H g a b y = y g b a y
P m       = m H m m m m
54 bits     000101010101100000000001010101101111011011101010101010
~~~

As in [366](366-permutations.md), write $M=C_t$, $X_0=M$, $X_{k+1}=H X_k$. Use full β-normalization without η. Write $F^{[r]}A$ for iteration, including $F^{[0]}A=A$. We first solve $X_h M M M$ for independent $h,t\ge2$.

## How a swap builds a counter

We can store data in partially applied heads. Every member of

$$
 T ::= M \mid X_k\,T \mid X_k\,T\,T \qquad(k\ge1)
$$

has a full normal form. Indeed $X_k$ itself normalizes by induction on k. If its final y has yet to arrive, the head of its body is a bound variable and each argument can be normalized separately. This proves the assertion by induction on T.

For $k,r\ge1$ abbreviate $(X_k^{[r]}A)\,B\,M$ by $P(k,r;A,B)$. The head rule gives

$$
 P(k,r;A,B) \to^* M\,X_{k-1}\,B\,(X_k^{[r-1]}A)\,M .
$$

At $k>1$ this becomes $P(k-1,t;B,X_k^{[r-1]}A)$. At $k=1$ the first two M's make the numeral of index $R=t^t$. The result is

$$
             D_1^{[R]}D_2\,M,\qquad
             (D_1,D_2)=(B,X_1^{[r-1]}A).
$$

Call this a checkpoint. Start at $P(h,1;M,M)$. Each descent exchanges the two positions. At the first checkpoint, $D_1$ is a stack of $t-1$ copies of each **even** head $X_2,X_4,\ldots,X_{2L}$ on M, smallest outermost, with $L=\lfloor(h-1)/2\rfloor$. The other position has the odd heads strictly below h in the same pattern.

Read the multiplicity of $X_{2i}$ as the digit of place value $t^{i-1}$. Thus $D_1$ starts at $t^L-1$. When $D_1=X_j Z$ with j even, expose one iterate. This gives

$$
 P(j,1;Z,W),\qquad W=D_1^{[R-1]}D_2.
$$

On descending to the next checkpoint, Z gets $t-1$ copies of every even head below j. W gets $t-1$ copies of every odd head below j. All this data is in T, since applying the unary $D_1$ to one further argument is safe. The removed digit had weight $t^{j/2-1}$. All the new even digits together have weight $t^{j/2-1}-1$. **Each restart subtracts exactly one.**

For example at base two and height seven the digit strings go from 111 to 000 in seven restarts. The head labels consumed are $2,4,2,6,2,4,2$. They are independent of the growing data in the other slot.

At zero the first position is M, so the final expression is

$$
             (M^{[R]}D_2)\,M =_\beta D_2^{[t^R]}M .
$$

This identity follows by composing an iterator t times at each application of M. The outside $D_2$ is always $X_1$ applied to one argument. Applying it once more leaves one binder, with a body of the form $y\,M\,U\,V\,y$. All arguments normalize by the grammar. This proves full normalization and failure of numericality for every $h,t\ge2$. On the diagonal, zero gives the identity and one gives $C_1$.

## Exactly how large is the output?

Count unshared BLC bits. Write $m=5t+6$, $q_k=m+25k-6$. The normalized $X_k$ has length $m+25k$ by inspection of its three binders and neutral body. Consequently $X_k Z$ adds $q_k$ to the size of Z. Supplying a further argument W replaces a three-bit variable and removes a two-bit binder, adding $|W|-5$.

Set $N=t^L$. Let $B_b$ be the first slot representing b and $d_i(b)$ its base-t digit in place i, units first. Then

$$
 |B_b|=m+\sum_{i=1}^{L}d_i(b)q_{2i}.
$$

Write $S$ for the final size of the second slot. Its initial value and all subsequent additions are

$$
\begin{aligned}
 S_0 &= m+(t-1)\sum_{1\le k<h,\ k\ {\rm odd}}q_k,\\
 S &= S_0 +(R-1)\sum_{b=1}^{N-1}(|B_b|-5)
     +(t-1)\sum_{i=1}^{L}(t^{L-i+1}-1)q_{2i-1},\\
 |\mathrm{NF}(X_h\,M\,M\,M)| &= m+t^R(S-5).
\end{aligned}
$$

The first increment counts the $R-1$ copies in W. The odd head $2i-1$ is restored precisely when the bottom $i-1$ digits of b are zero, i.e. at positive multiples of $t^{i-1}$ below N. Each digit sums to $N(t-1)/2$ on the whole counter for $L>0$. Thus the [size routine](../hydra_permutation.py) need never run the counter or expand the final power. At $h=t=2$ the answer occupies 752 bits. At $h=t=3$ it occupies $21+6158\cdot3^{27}$ bits.

For $h=t=n\to\infty$ the sum of the even $q_k$ is $\Theta(n^2)$ and the digit sum is $\Theta(Nn)$. The copy term dominates the initial and wrapping terms. The exact asymptotic order of the diagonal output size is therefore

$$
        \Theta\!\left(n^{\,n^n+n+\lfloor(n-1)/2\rfloor+3}\right).
$$

## More slots, more counters

Now let $d\ge3$, $m'=d-1$, and take any one-copy operator

$$
 H g\,a_1\cdots a_{m'}\,y=y\,g\,a_{\pi(1)}\cdots a_{\pi(m')}\,y .
$$

Let $f=\pi^{-1}$ send each old position to its new position. Let the cycle of 1 have length $\ell>1$. Let s be the smallest position **other than 1** in that cycle. Require that the positions $2,\ldots,s-1$ lie on pairwise disjoint orbits of $f^\ell$. This is automatic for $s=2,3$ and for any transposition moving position 1.

**Theorem.** Under this condition, for every $h,t\ge2$ the full normal form of $X_h$ applied to d copies of M exists and is a nonnumeral. The number of initial binders is

$$
                 \min\{f^k(1):1\le k<h,\ f^k(1)\ne1\}-1.
$$

The set contains $f(1)$. Once $h\ge\ell$ the answer is exactly $s-1$. The argument below proves termination even when some intermediate stacks move to different positions between uses.

### The head calculation

Generalize P to $(X_k^{[r]} A_1) A_2\cdots A_{m'} M$. Replace the first position by $X_k^{[r-1]}A_1$ and move every position by f. The new head is $M X_{k-1}$, so for $k>1$ descend with exponent t as before. At $k=1$ we reach a checkpoint

$$
              M\,M\,D_1\cdots D_{m'}\,M .
$$

In a descent starting at $P(j,1;\ldots)$ each original slot moves by $f^j$. The only new wrappers are $t-1$ copies of $X_k$ for $1\le k<j$, inserted at the first position with k moves left, hence ending at $f^k(1)$. This observation also describes the initial descent with $j=h$.

Set $Q_1=t^t$, $Q_{i+1}=t^{Q_i}$. If the first $i-1$ slots are M, the prefix before $D_i$ is $C_{Q_i}$. Suppose $i<s$ and $D_i=X_j Z_1\ldots Z_i$. Expose one of the $Q_i$ iterates. We get

$$
 P(j,1;Z_1,\ldots,Z_i,\ D_i^{[Q_i-1]}D_{i+1},\ D_{i+2},\ldots,D_{m'}).
$$

Thus we prepend $Q_i-1$ copies of $D_i$ to the next slot **before** the j moves. We will prove that every j used here is divisible by $\ell$. The rotations therefore preserve the separate orbits of the active slots $1,\ldots,s-1$. The wrappers from the first position can only affect the orbit of 1.

### Which saved arguments come back?

We give the induction explicitly because a slot can rotate away with a very large stack on it. Counting just the currently visible stack can miss a later return.

An event of level i starts at a checkpoint with slots below i empty (equal to M) and slot i nonempty. It takes the indicated head step and continues through all lower-level work until the lower slots are again empty. A sweep repeats such events until slot i is also empty. Empty here refers to its active position, even if other positions in the orbit still contain data. At level i we track the active data E in slot i. Write $\sigma_i(E)$ for its successor after one event, $\delta_i(E)$ for that event's number of rotations, and $\Gamma_i(E)$ for the total rotations of the complete sweep. The induction proves the following facts.

* A sweep is finite. Each event restores the phases of all orbits through i, meaning the total rotation acts as the identity on those orbits. Inactive stacks there cannot enter the active positions at an event boundary.
* The event prepends $Q_i-1$ copies of E to the next slot at the start. All remaining work in the event touches higher orbits only by rotation, apart from the wrappers on the cycle of 1. Here and below a stack frame E applied to a tail U means the ordinary application $E\,U$.

At level one use the counter above with labels $\ell,2\ell,\ldots$ in place of the even labels. It starts at $t^{\lfloor(h-1)/\ell\rfloor}-1$. For a nonzero b the first head j is a multiple of $\ell$. It is removed and all lower places filled, so $\sigma_1(b)=b-1$ and $\delta_1(b)=j$. This proves both properties.

Suppose the properties hold at level i and $i+1<s$. Start with an empty orbit of slot $i+1$ and perform a level-i sweep. Each state E visited emits $Q_i-1$ frames into position $i+1$. The remaining rotation including this event is exactly $\Gamma_i(E)$. Thus **precisely the frames for which $f^{\Gamma_i(E)}(i+1)=i+1$ finish in the active stack**. The others have rotated away. Call frames passing this test eligible.

The active stack at level $i+1$ consists of eligible nonempty level-i states on M. To pop $E\,U$, compare its head step with the first step of the level-i sweep of E. Both expose the identical $X_j$ and its first i arguments. The extra argument is U. The first push that would put E into position $i+1$ is omitted, and the level-$(i+1)$ push goes into position $i+2$ instead. All lower work is identical, since its orbits are separate. Three consequences finish the induction.

1. The event finishes after a rotation of $\Gamma_i(E)$. Eligibility restores U to its active position, and all lower phases return by induction.
2. On top of U we find the eligible frames emitted by the **proper successors** of E in its sweep, most recent first. Each comes from a strictly shorter remaining sweep. No dormant frame has entered the active stack.
3. Give each frame the number of level-i events left in its sweep. The multiset of these positive integers decreases. One integer is removed and replaced by finitely many strictly smaller integers. Equivalently compare multiplicities lexicographically from the largest initial integer downwards.

This proves termination and both properties at the next level. Nonempty data at level i has the required form $X_j Z_1\ldots Z_i$ because it is a nonempty frame of the previous level applied to its tail. In particular every exposed j was already a multiple of $\ell$ at level one. Starting from the initial descent, do the first sweep, then the second, and so forth through $s-1$. Each new orbit was empty before the preceding sweep began filling it. At level $s-1$ we can ignore outgoing data in slot s for the descent proof.

### Why there is a full normal form

Use the enlarged grammar with M and $X_k$ applied to at most $d-1$ grammatical arguments. Every push at an active slot i applies a head with i arguments to just one more, so the result remains grammatical. Wrappers do too. This covers all inactive slots, including the ones that never rotate back.

After at least one restart the final descent length j is a positive multiple of $\ell$. Slot s is wrapped by at least one unary head because $s=f^k(1)$ for some $1\le k<\ell$. With no restarts, the first nonempty position p is the least position visited by $f^k(1)$ for $1\le k<h$ and is also unary. In the restart case $p=s$, and the initial descent had $h>\ell$, giving the same minimum after excluding 1.

The numeral prefix now iterates that unary head on the next argument (possibly the final M). The outer head has $p-1$ binders left after all trailing arguments. The inside iterates remain grammatical. The answer has neutral head y, with $d+1$ arguments, and cannot be a Church numeral. This finishes the proof.

## What the proof leaves open

The criterion is sufficient. It says nothing when 1 is fixed, or when two active stacks can rotate onto one another. It uses exactly one g. The 61- and 68-bit swaps have more copies. [Report 366](366-permutations.md) gives a different obstruction for those.

The [atlas](../results/hydra-permutations.csv) contains 113 applications of the theorem through 100 bits. The [tests](../test_hydra_permutation.py) replay the ordinary combinator rules, including a rotating second stack, and compare the swap length formula through height ten at base two. They omit literal runs that would expand enormous powers. These finite checks support the handwritten proofs. The new claims have no Lean formalization.

~~~sh
python3 -m unittest test_hydra_permutation
python3 -c 'from hydra_permutation import swap_bits; print(swap_bits(3,3))'
~~~
