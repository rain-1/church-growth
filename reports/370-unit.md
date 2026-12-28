# 370. One permutation, two opposite behaviors at base one

Fix the base $M=C_1=\lambda f x.f x$ and vary the height h independently. Use the swapped operators of [368](368-swap.md) and [369](369-copies.md), $X_0=M$ and $X_{i+1}=H X_i$. We first ask for weak head normalization by call-by-name, then the literal β-normal form without η when available.

| Height | Two copies, order b a | Three or more copies, order b a |
|---:|:---|:---|
| 0, 1 | $C_1$ | $C_1$ |
| 2 | one binder, nonnumeral | $C_1$ |
| 3 | two binders, nonnumeral | $C_1$ |
| 4 and above | no weak head normal form | $C_1$ |

The input is $X_h M M M$. The underlying permutation is the same transposition in both columns. Cycle structure alone cannot determine termination, let alone a growth ordinal. The fixed base is important. These are not diagonal inputs other than at one.

## Exact returns from four labels

At this base, starting from a spine of bare $X_i$'s, the head always sees another such spine. Write just the indices. At two copies use

$$
 0\,a\,b\to a\,b,\qquad i\,a\,b\,y\to y\,j\,j\,b\,a\,y \quad(j=i-1).
$$

A zero deletes itself and a positive head expands. Let $F(i,a,b,y)=(u,v)$ mean that the four labels clear to $u,v,y$ the first time the length drops to three. Every move before then has enough arguments. Any trailing arguments are untouched.

* Set $F(0,a,b,y)=(a,b)$.
* For $i>0$ first return $(p,q)=F(y,j,j,b)$. The spine is now $p,q,b,a,y$. Return $(r,s)=F(p,q,b,a)$, leaving $r,s,a,y$. The last call $F(r,s,a,y)$ supplies the answer.

These equations are necessary and sufficient for a finite return. The splitting points are the first passages below lengths six, five and four, respectively. A decrease is always by exactly one. Induction on the length of the run gives a finite derivation for every successful return.

Cap each label at four. For the symbol 4 allow **both** possible decrements, 3 and 4. Use the same choice at both copies. Start from the zero rule and add every successful triple of calls until no new pair appears. All concrete returns project to entries in this least relation. A missing entry therefore proves an infinite demanded head reduction.

Here is the complete size of the fixed point, counting input quartets by their first symbol.

| First symbol | 0 | 1 | 2 | 3 | ≥4 |
|---|---:|---:|---:|---:|---:|
| Successful quartets | 125 | 50 | 34 | 37 | 0 |

No finite derivation uses a first symbol 4, even at an internal call. Consequently every abstract derivation lifts to every concrete representative. The only nondeterministic decrement is never invoked. Inductively each passive symbol just keeps its actual value as it travels through the calls. Thus the procedure is exact on **all** bare quartets. The 246 successes each have a unique capped return. The other 379 states diverge.

With trailing zeros the returns at heads 0,1,2,3 are respectively $000,000,100,020$. The last two read $X_1 M M$ and $M X_2 M =_\beta X_2 M$. Both normalize by leaving the final y free in the body under its binder. Neither is a numeral. The first is missing one argument, the second is missing two.

## Why an extra copy prevents this loop

For any $d\ge2$, any permutation of the $d-1$ intermediate arguments and $c\ge d$, a bare head and d arguments at base one always clear to a permutation of the d arguments. Induct on the sorted multiset of the $d+1$ labels, largest first.

A zero deletes itself. At a positive head i the first new head is the old final argument y. The next c positions are copies of $i-1$, followed by the d original arguments in the new order. First clear y with d of the copies. This call has a smaller multiset because it retains y, loses i and replaces all the remaining labels with labels strictly below i. It returns d identical copies. We now have c copies of $i-1$ and the original arguments. Clear each copy in turn on the d arguments immediately following it. Each such window consists of at least one lowered label and a submultiset of the original arguments. Each call is strictly smaller by the same comparison. The call removes its head and only permutes its arguments, so after c calls exactly the original arguments remain. In particular d zeros yield $C_1$ by ordinary β-normalization.

## A compact independent-height experiment

The same bare steps work with $I=\lambda z.z$ as the zero label, since a zero still deletes itself in every window. The programs $\lambda m.m\,H\,I\,I\,I\,I$ cost 69 and 76 bits for two and three copies. On input $C_h$ the two-copy program has full normal forms exactly through three and diverges weakly at all larger heights. The three-copy program returns I everywhere.

## Replay

The finite fixed point is computed by [unit_table](../hydra_swap.py). It checks uniqueness and the absence of successful capped heads before using the converse. [The test](../test_hydra_swap.py) also runs the bare head rules independently on representatives of all 246 successes. Termination of the abstract construction follows from the finite state space and monotone insertion. The proof for the unbounded inputs is handwritten.

~~~sh
python3 -m unittest test_hydra_swap
~~~
