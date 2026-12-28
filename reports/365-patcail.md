# 365. Five Patcail programs, one machine

The [Busy Beaver Wiki table](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions) credits Patcail for closed programs of 90, 94, 95, 96 and 100 bits. We can put all five in order without comparing ordinal notations. The shared core appears in [BO.lam](https://github.com/tromp/AIT/blob/master/fast_growing_and_conjectures/BO.lam). Here we use full β-normalization without η and compare literal Church indices. Comparing unshared BLC normal-form sizes gives exactly the same order, since $C_k$ takes $5k+6$ bits.

Let $H\,g\,a\,b\,y=y\,g\,g\,g\,a\,b\,y$ and $P=\lambda m.m\,H\,m\,m\,m\,m$. Write $A(h,t)$ for the numeral index of $H^{[h]}C_t$ applied to three more copies of $C_t$, and $p(t)=A(t,t)$ on positive t. These functions are total there by [315](315-hydras.md).

| Closed size | Operation | Exact output index |
|---:|---|---|
| 90 | Use $C_2 C_2$ as the iterator, with seed two | $A(4,2)$ |
| 94 | Use $C_2 C_2 C_2$ as the iterator, with seed two | $A(16,2)$ |
| 95 | Use $C_3 C_3$ as the iterator, with seed three | $A(27,3)$ |
| 96 | Apply P twice starting at two | $p^{[2]}(2)$ |
| 100 | Apply P four times starting at two | $p^{[4]}(2)$ |

The first three equalities use $C_a C_b=_\beta C_{b^a}$ for positive indices. In the last two programs the function being iterated is P itself. Each completed answer supplies both parameters of the next computation.

**Theorem.** These five values are strictly increasing in the order shown.

## The parameter comparison

The following works for every fixed pair $(d,c)$ of [364](364-family.md), including pairs with unknown totality. For base $t\ge2$ and any finite saturated calculation on a tree of mass m (number of raw nodes), the number of saved outer applications is at least $m-1$. Indeed a positive expansion adds the mass of the residual copied ancestor plus $c-1$. A zero repetition adds $(t-1)$ times the mass of the residual parent, less one. Both changes are nonnegative. Only saves reduce mass, by one each. The terminal mass is one.

Whenever $A_{d,c}(H,T)$ exists with $H\ge h$ and $T\ge t\ge2$, the smaller problem also succeeds. The [projection argument](361-j.md) lowers the starting label and uses fewer copies at zero moves, so its save count cannot be larger. A strictly larger base already strictly increases the index $t^{t^k}$ at fixed save count k.

If $H>h$ at fixed base, expand the higher starting label **once**. The first new link has label $H-1\ge h$. Delete its descendants and lower it to h. This is the smaller start. At least one node was deleted, so [strict pruning](355a-strict.md) gives a strictly smaller save count. Its proof applies here verbatim with the general mass changes above. Thus either strict parameter change gives a strict output increase on the common domain. In particular every diagonal is strictly increasing on its successful inputs from two, and a failure excludes all larger inputs. Positive running maxima after the first success at two are therefore attained at the last successful input so far. This observation is specific to these canonical diagonals.

## The change at 96 bits

The parameter comparison settles the first three rows. To cross from the third to the fourth, it suffices to show $p(2)>27$.

At $(d,c)=(3,3)$, height two and base two, the initial tree has four nodes. The first expansion leaves seven. Its remaining computation must save at least six heads by the mass bound. Therefore

$$
 p(2)\ge 2^{2^6}=2^{64}>27 .
$$

Both coordinates of $A(p(2),p(2))$ strictly exceed those of $A(27,3)$. Finally $p(t)>t$ for $t\ge2$ even using just the initial mass bound. This proves the last comparison.

An additional consequence of [362](362-upper.md) is $A(16,2)<E(16)$ and $E(23)<A(27,3)<E(27)$ in the project's specific hierarchy. The proof of the five-way order is independent of those estimates. The 87-bit two-copy program uses a different c. This comparison does not locate it among the five.

## Reproduction and limits

Run `python3 -m unittest test_hydra_family.Family.test_patcail_wrappers`. [The test](../test_hydra_family.py) constructs all five closed terms from the same operator, checks their bit lengths and reparses the encodings. The [periodic dilation tests](363-dilation.md) cover the underlying projection moves. The mathematical ordering is handwritten. It gives no maximality result at these bit lengths.
