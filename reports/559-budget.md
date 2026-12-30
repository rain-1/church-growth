# 559. Why the direct compiler cannot fit below 80 bits

[The 90-bit construction](551-wire.md) · [A 77-bit candidate that diverges](556-seed.md) · [Normal actions](557-fold.md) · [The two-capture lemma](558-basis.md) · [Check the budgets](../budget559.py)

Can the short program manufacture its own basis at run time, using the Church numeral for free? In one large family we can settle the question without limiting the search depth. The last case has just enough space for the input to supply duplication. It still cannot build the basis.

## Exactly what the theorem rules out

Use pure untyped lambda calculus, β reduction without η, and the Church input $C_n=\lambda f x.f^{[n]}x$. For growth we score literal numerals after full normal-order reduction. For universality we ask about β-convertibility, including targets with no normal form.

Consider the following source, expanding the two action bodies in place.

~~~text
U = λn.n (λg t x.g (g t L) R) (λu.u) n n
~~~

L and R may be arbitrary expressions with free variables drawn from x and n. They may repeat variables, contain redexes or fail to normalize. They cannot consult the accumulated continuation t or the previous fold g. This independence is what makes a leaf computable by walking a word. Read 0 as L and 1 as R. Start at a fresh variable z. Each letter replaces x in its body with the current expression and n with the same $C_n$, by capture-avoiding substitution. Write the result as $V_{w,n}(z)$.

**Theorem.** For a source of at most 79 BLC bits, the family of open pushes
$$
\{P\text{ closed}:\exists n\ge1,\ \exists w,\quad V_{w,n}(z)=_\beta z\,P\}
$$
cannot contain all three of
$$
K=\lambda a b.a,\quad S=\lambda f g c.f\,c\,(g\,c),\quad
\mathrm{Pair}=\lambda a b k.k\,a\,b .
$$

Words can be arbitrarily long. We even allow a **different positive numeral for each target**, and do not require the word length to agree with the numeral. The [90-bit source](552-fold.md) pushes all three, since it has instructions for S, K and application. So the minimum size of a source of this shape with arbitrary open pushes lies in **[80,90]**.

This is a bound on a method. A program that builds only a special encoded state, relies on interactions between leaves, or gets universal record growth without enumerating terms may avoid it. In particular **35–90** remains our interval for the minimum size of an unrestricted record beating every total computable function.

## Three expenses the compiler must pay

Assume all three pushes exist. Substitute the closed identity I for z in each witness. At every step the current expression is closed. Copies of it contribute no new free variables to the enclosing syntax.

* **Storage.** By the [two-capture lemma](558-basis.md), producing Pair requires some active abstraction whose body mentions its own variable and at least two variables captured from earlier binders. Neither I nor a Church numeral has such an abstraction. It must come from an action. Thus three distinct ordinary variables occur within the same binder body. The two static inputs x and n do not count.
* **Erasure.** Producing K requires some unused ordinary binder. Every binder of I and every positive numeral is used. Contraction of a redex with a used binder preserves every free occurrence of its argument at least once. So a term with only used binders cannot acquire an unused one.
* **Duplication.** Producing S requires a binder with at least two uses. A term with at most one use per binder is affine, which is preserved by contraction. Multiple copies of a closed expression retain separate binders. Thus some action must repeat an ordinary variable **or mention n**.

All three implications use confluence, since the requested targets are normal. We do not apply the [single-variable operand test](557-fold.md) to the ambient numeral. As [558](558-basis.md#why-the-input-numeral-matters) illustrates, that would be unsound.

The fixed part of the source costs 45 bits, leaving at most 34 for L and R combined. Each abstraction and application costs two bits. A variable with zero-based de Bruijn index i costs $i+2$. In particular x costs at least two and n at least five under the four binders n, g, t, x.

Both actions must use x. If one omits it, using that letter permanently loses z. With only one usable action independent of n, all words are powers of the same operation and commute. But the two pushes, composed in opposite orders, yield the distinct normal forms $z\,K\,S$ and $z\,S\,K$. If the sole usable action mentions n, that action needs four binders (three active and one unused), five leaves (three simultaneous variables, x and n) and four applications. This costs at least $8+(9+2+5)+8=32$. The other expression without x costs at least four, exceeding the budget.

## Why a stack of erasers cannot be the second instruction

We will need a small lemma about a fixed pair of operations. Suppose one is $E(x)=\lambda a_1\ldots a_j.x$, possibly $j=0$. Fix any numerical parameter in the other action A.

**Lemma.** Over all words, there is at most one β-class of arguments P with result $z\,P$.

If A on a fresh variable has no weak head, it still has no weak head after any substitution for that variable. The head reductions on a free variable can be followed under substitution right up to a first encounter with that variable, which would itself be a weak head. If A reaches an abstraction, every use of it yields a leading binder. Neither case can finish a push, even after further wrappers.

In the remaining case A on a free variable reduces at the head to $x\,Q_1(x)\cdots Q_m(x)$. For $m=0$ there is no push. For $m>0$ the state can always be written as unused binders around z with a list of arguments. E adds binders. A consumes up to m binders and appends the remaining arguments, with the old state substituted into each Q. In particular, once an argument has reached z, **it is never replaced**. To finish with exactly one argument, the first nonempty list must be made from exactly $m-1$ unused binders around bare z. The only possible argument is therefore
$$
Q_m(\lambda a_1\ldots a_{m-1}.z).
$$
This proves the lemma even if some of the other arguments diverge or A repeats x.

## The static case

Without the numeral, count leaves across the two expression trees. The three simultaneous variables cost at least $2+3+4=9$. A repeated occurrence costs at least two more. The two x leaves cost at least four. These six leaves require four applications across the two trees. The three used binders and the unused one cost eight bits. The total is at least
$$
9+2+4+8+8=31.
$$

A seventh leaf would cost at least four more bits including its application. Hence there are exactly six. The action with the three simultaneous variables must contain the repeated occurrence too. If the repetition were on the other side it would take two leaves there besides x, requiring seven overall. Hence the other action has just one leaf, x, under some number of unused binders. The lemma excludes the two pushes.

## Spending every last bit on the input

Now suppose n occurs. Six leaves again suffice for a lower bound. Charge the three simultaneous variables, one input and two placeholders. The cost is at least
$$
9+5+4+8+8=34.
$$
This is equality. All leaves have minimum costs, so neither occurrence of x nor n can be under any local binder. The three ordinary references have indices exactly 0, 1, 2 and a common enclosing active binder. There are no other ordinary leaves. They must form one tree under the three consecutive active binders. Any extra binder separating these three, or inside their common body, would increase a required index. The unused binder cannot enclose x or n. So it surrounds the three active ones. In other words, the only closed subexpression needed as a building block is
$$
Y=\lambda d a b c.t,\qquad t\in\{(u\,v)\,w,\ u\,(v\,w)\}
$$
where $(u,v,w)$ permutes $(a,b,c)$. In particular $Y\,M$ is the same closed abstraction $D=\lambda a b c.t$ for every M.

The two actions are application trees on the four objects $x,x,n,Y$, each using one x. Here are all possibilities.

**Split n and Y.** One action is $x\,C_n$ or $C_n\,x$, the other $x\,Y$ or $Y\,x$. The latter order loses x immediately. If both append, the only single pushes are $C_n$ and Y, neither K nor S. For the remaining pair, a run of j operations $x\mapsto C_n\,x$ before the first append of Y yields
$$
(C_n^{[j]}z)\,Y=_\beta z^{[n^j]}Y.
$$
This follows by induction on j. Subsequent applications can only append arguments to this exposed z or wrap the result in another iteration. Applying such an iteration to Y uses its previous value at least once at the head since $n\ge1$. Thus the first argument of z is permanently either Y or a term headed by z. Neither reduces to K or S.

**Keep n and Y together.** The other action is bare x. Erase those identity steps and consider the three-leaf expression. Its two possible associations and six permutations are covered by the following list.

| Head pattern | Consequence |
|---|---|
| $Y\,M$ or $Y\,M\,N$ | In the first case M contains both remaining leaves and is ignored. In the second the result is $D\,N$ with two leading binders. |
| $C_n\,(M\,N)$ | Always returns an abstraction. |
| $C_n\,Y\,x$ | Returns D for positive n. |
| $C_n\,x\,Y$ | On z the result is $z^{[n]}Y$. Further iterations keep its first argument. |
| $x\,M\,N$ | Already gives z two arguments, which cannot be removed. |
| $x\,(Y\,C_n)$ or $x\,(C_n\,Y)$ | The only possible single arguments are D and $\lambda v.D$ respectively. |

D has three used binders and no duplication. Neither it nor its wrapper can be K or S. This proves the theorem, including the case where the compiler changes n from word to word.

## Reproduce the boundary

~~~sh
python3 -B budget559.py
~~~

The [counter](../budget559.py) records local variable use, active captures, erasure, duplication, single-leaf expressions and the two static variables by length and binder depth. It treats the input at its actual de Bruijn index. No β reduction is needed.

| Both actions mention x and pass the three expense tests | Ordered pairs through 79 bits |
|---|---:|
| Static, including the identity as a possible wrapper | 28,896 |
| Numeral present, with a single-leaf action | 288 |
| Numeral present, n and Y split | 96 |

In the last row there are 12 choices of Y, two orders for each application and two ways to assign the letters. The counts include redexes and are a check on the hand argument. The [normal-action census](557-fold.md) also uses a separate operand filter. The [whole-program census](558-basis.md) asks a different question about enumeration by any means. These are mathematical proofs and executable checks without a Lean certificate.
