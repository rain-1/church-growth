# 471. Forgetting the rigid part of a computation

Six of the [57-bit candidates](../results/orders60.tsv) normalize and lose to the [61-bit w218 reference](383-triple.md). Rows here are one-based data rows, omitting the header. Each source has the form

$$
 M=C_2=\lambda f x.f(f x),\qquad T=\lambda a b c.t,\qquad
 A=\lambda u.u(u T),\qquad (\lambda x.x x) A .
$$

We score unshared BLC syntax after full β-normalization without η. Application associates left, and $C_n=\lambda f x.f^{[n]}x$ with brackets for iteration.

| Row | Rule | t | Proof |
|---:|---:|---|---|
| 1 | 0 | $c(b(a M))$ | 1,596 distinct application or readback calls |
| 3 | 5 | $c(b(M a))$ | 252 calls |
| 4 | 49 | $b\,a\,M\,c$ | Expansion of Melo |
| 6 | 59 | $b\,M\,a\,c$ | Expansion of Flip |
| 7 | 86 | $a(M\,b\,c)$ | 366 calls |
| 8 | 88 | $a(M b)c$ | 361 calls |

## A finite proof with a single rigid value

Set $S=T(T T)$. Opening the source gives $A A\to A(A T)\to (A T)((A T) T)\to^* S(S T)$. We can now compute entirely on application trees of T and M. The [checker](../first57.py) uses a cache shared by applications at different binder depths. Its key observation is that every variable-headed result with normalizable arguments behaves alike for future applications. Its actual content matters for scoring, which we bound separately.

We use these descriptions of classes of terms up to β-conversion.

* R describes any variable applied to zero or more arguments with full normal forms.
* M or T with fewer than its arity of operands describes the literal operator applied to representatives of those descriptions.

Evaluate an application by evaluating its two subexpressions, then applying the following rules. A partial application of M or T collects an operand. At saturation evaluate the corresponding body on the saved descriptions, so the M rule applies the same operator twice. Applying R to a new operand requires reading back the whole operand successfully. The result is again R.

To read back R, succeed immediately. For any partial application choose a fresh variable z described by R, apply the value to z, then read the result back. This is justified because the partial application reduces to an abstraction before z is supplied. Under that abstraction, the calculation is exactly the readback on z up to renaming. In particular no η-contraction is needed.

An application proof works for every representative of the given descriptions. This follows by induction on the proof using the β rules at saturation and the readback property for R. Fresh variables in this proof are rigid throughout the scope of each readback. The evaluator never uses a readback as the body of a lambda that could later receive a different argument. Therefore the cache can reuse a finished proof under different binders. A recursive call still in progress is never used as evidence. Exhausting the resource budget leaves the program open.

For a concrete size estimate, measure a representative by the maximum of 32 and the following quantities. For R take its normal-form node count. For a partial application use the parameters of the captured operands. For a readback result take its node count. Starting with bound z on the inputs, **one primitive construction** outside its child proofs raises that bound to at most $4z$. This covers constructing the rigid application after its new operand has been read, the fresh variable, partial application, and introducing the readback binder. Saturated applications merely pass through the results of their children.

For this table each saturated body has at most three binary applications when M counts as one leaf. Thus each application or readback call has at most three direct children in the derivation. Use an extra root for $S(S T)$ with six binary applications. Every proof has fewer than 2,000 distinct calls and all dependencies point to earlier completed calls. Its unfolded derivation contains fewer than $8^{2002}$ nodes. Chaining the primitive bound along a traversal gives at most $32\cdot 4^{8^{2002}}$ normal-form nodes. A tree of n nodes costs at most $n(n+1)$ bits. Even this bound is below a tower of six twos, while the reference already starts with eighteen twos. This loose comparison needs no assumption about runtime or sharing.

## Two 49-bit answers behind a new binder

For rows 4 and 6 delete the final binder c and argument c in the definition of T. This gives exactly the 49-bit sources [Melo](385-melo.md) and [Flip](391-flip.md) respectively. Deletion is a way to find the proof. To score, we must account for the original binder.

Say a decorated term is obtained by wrapping arbitrary subterms u in $\lambda z.u\,z$ with z fresh. Allow multiple wrappers, each with a plain new z operand. Wrapping can be done recursively on the original syntax. If an undecorated term reduces by one β step, its decoration reduces by β to a decoration of the result. At the redex, wrappers around the operator shed themselves by β against the supplied operand. Then contract the original redex. Decorations commute with capture-avoiding substitution, since the introduced z's are fresh. Any wrapper around the redex itself can stay. Reductions under a surrounding decoration can take place inside it. Induction therefore transports any finite β-normalization.

In particular, when the shorter source returns $C_n$, the expanded one reaches a decorated $C_n$. A wrapper around an abstraction contracts by β to a renaming. So does an outer wrapper around another wrapper. A wrapper on f used as an operator sheds itself on its operand. What is left is $\lambda f x.w$, with n uses of $u\mapsto f u$ and at most one surviving wrapper in each of the $n+1$ gaps. As in [464](464-orders.md), this is a full normal form of at most $16(n+2)^2$ bits. This argument bounds the expanded answers without assuming exact equality of their lengths.

Flip's index is below Melo's by 391. For Melo write $p=d_2(2)$ as in [390](390-level.md). Already the first call $K(p)=d_{2p^2}(2)$ of Double exceeds $16(p+2)^2$, since each further row at two at least exponentiates its predecessor and p is larger than 16. The reference beats Double by 390. This closes both comparisons.

## Replay

~~~sh
python3 -BO first57.py
~~~

The script checks the ledger and the common opening, runs the four bounded proofs and verifies the two expansions. The size estimate and the expansion simulation are handwritten. The calculation does not decide optimality at 57 bits.
