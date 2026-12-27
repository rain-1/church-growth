# 301. A common obstruction on the odd inputs

Two of the [five unranked programs](293-total.md) have a common necessary condition for success. Fix an odd $n\ge5$, $M=C_n=\lambda f x.f^{[n]}x$, $q=n^n$, $T a b=b\,M\,a$, $S x=x x$. The programs at M are

```text
000101100001101000000101101110110    M S T
0001011000011000000101101111011010   M (λx.x T) M
```

Use weak head reduction by name and full β-normalization without η for the actual score. Write
$$
 W_i=T^{[i]}T,\qquad D_h=W_h^{[q]}M,\qquad B=W_1,\qquad C=W_2.
$$

**If either program normalizes then no β reduct of $D_2$ contains $C W_j$ for any $j\ge2$.** In particular $B^{[q]}M$ cannot reduce to a positive composition power of T. This criterion does not require the exact indices of any large numerals reached on the way.

## A return with no parity condition on the gap

Positive levels are strict appenders. Recall the [pair rule](211-gap.md)
$$
W_i W_j=W_{j-1}^{[q]} W_{i-1}\quad(i,j\ge1).
$$
For $i,j\ge2$ the innermost application is demanded, replacing $(i,j)$ by $(j-1,i-1)$. When $j=1$ the result instead is $W_{q+i-1}$. A surrounding $W_i$, if present, therefore gives $(i,q+i-1)$.

For any $j\ge2$ the pair $(2,j)$ immediately demands $(j-1,1)$, **with a surrounding copy of $W_{j-1}$**. The next pair is $(j-1,q+j-2)$. In other words, the original gap has disappeared and the new gap is $q-1$.

Every pair $(a,a+q-1)$ now demands $(1,q)$.

* For odd a use $a-1$ swaps. These preserve the left-right order overall.
* For even a the swaps give $(q,1)$ with a surrounding copy of $W_q$. Its return produces $(q,2q-1)$. Now q is odd and the first rule applies.

Finally $W_1 W_q=W_{q-1}^{[q]} T$ forces $W_{q-1}T=D_{q-3}$. Thus $C W_j$ demands $D_{q-3}$ for **every** $j\ge2$. The surrounding copy matters. The bare call $W_q W_1$ alone returns an abstraction.

## Why this matters for both programs

Each $D_{h+1}$ for $h\ge1$ forces $D_h$, since $W_{h+1}^{[2]}M=D_h W_h$ and the remaining copies are strict. By [the diagonal calculation](288-square.md), $S^{[2]}T=W_q$ and the third square demands $W_2 W_2$ after swaps. This forces $D_{q-3}$ by the new argument. In the 34-bit program the first three steps give $W_n T=D_{n-2}$ by [note 298](298-strip.md). Both therefore demand $D_2$.

Now assume a reduct of $D_2$ contains $C W_j$ with $j\ge2$. By the above forward calculations this subterm reduces in a positive number of steps to a term containing $D_{q-3}$, hence one containing $D_2$ again. Repeating below the occurrence constructs an infinite β reduction. Every binder in both programs after expansion is used at positive n. By [non-erasure](224-relay.md) neither program can have a β-normal form. A subterm need not be demanded at weak head, so the general criterion only asserts failure of full normalization.

For the special case, suppose $B^{[q]}M$ reduces to $T^{[r]}$ with $r\ge1$. Then
$$
 C^{[2]}M=(B^{[q]} M) B \longrightarrow^* T^{[r]}B=W_{r+1}.
$$
The third copy gives exactly the forbidden pair. Here it is compulsory, so both diverge even at weak head by the [head cost argument](115-spine.md).

## What remains

The hard question has moved to the orbit of a **single** operator B. A positive power at the specified time would suffice for the last argument. Other shapes could also lead to forbidden pairs later in the computation. We have no proof of either event throughout the odd tail. No row was removed from the unrestricted race by this conditional argument.

Run `python3 -m unittest test_partial34.Mathematics.test_odd_return`. The check expands individual demanded pairs for sample odd q and verifies the predicted target and number of swaps. The proof above allows arbitrarily large gaps.
