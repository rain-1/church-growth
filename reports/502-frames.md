# 502. Three answers of 65,536 and two different uses of a tower

Among the [955 residual 38-bit programs](../results/unrouted/remaining38.csv), three return exactly 65,536 on input two. One builds a tower. The other two build **the hierarchy that iterates towers**. One of those has no numerical output at any odd input.

The [frame prover](../frames502.py) covers 23 of the 955 independently, including all three. Its conclusion excludes domination of every total computable function. It still admits growth beyond every primitive recursive function.

## The three sources

Apply the program to $M=C_n=\lambda f x.f^{[n]}x$, where brackets in a superscript mean iteration. Use full normal-order β reduction without η. Only a literal $C_k$ scores k. Keep the highest score so far, starting at $-1$. Juxtaposition associates to the left.

| Rank | BLC | Term |
|---:|---|---|
| 26462904 | `00010001010111010101000000101110101110` | $\lambda m.(\lambda a.m\,a\,a\,a)(\lambda a b.a\,b\,m)$ |
| 27834063 | `00010101100000010110110110100000011010` | $\lambda m.m\,(\lambda a b.b\,a\,a)\,m\,(\lambda a b.b\,b)$ |
| 27834382 | `00010101100001110000110110100000011010` | $\lambda m.m\,(\lambda a.m\,(\lambda b.b\,a))\,m\,(\lambda a b.b\,b)$ |

Write $X\langle Y:k\rangle$ for X followed by k operands Y, and $[Y]_k$ for the left-associated word of k copies of Y, starting with Y itself. For positive i and j, $C_i C_j =_\beta C_{j^i}$ by iterating the operation of taking a j-th power of a function. Hence $[M]_k$ at positive n is a tower with base n and height k, denoted $L_n(k)$.

**26462904.** Set $B\,a\,b=a\,b\,M$. Each B in the iteration appends one M behind the next argument. Thus
$$
M\,B\,B\,B =_\beta (B\,B)\langle M:n\rangle
=_\beta [M]_{n+2}\quad(n\ge1).
$$
Indeed $B\,B\,x=x\,M\,M$. At zero the result is $B\,B$, with one leading binder.

## Raising the level of iteration

For 27834063 take $p=2$. For 27834382 take $p=n$. Fix $n\ge2$ and set

$$
T_0=M,\qquad T_{i+1}=\lambda z.z\langle T_i:p\rangle .
$$

Both programs return $T_n(\lambda a b.b\,b)$. For the second, the inner m repeats the operation of appending one copy of a. The final selector discards the first copy, doubles the second, then leaves all the remaining copies in place. The result is therefore $[T_{n-1}]_p$.

**Pair lemma.** Every even word $[T_i]_{2q}$ for $q\ge1$ is a numeral $C_{E_i(q)}$. The following recurrences are exact, with n and p held fixed throughout.

$$
\begin{aligned}
E_0(q)&=L_n(2q),\\
E_{i+1}(1)&=E_i(p),\\
E_{i+1}(q+1)&=E_i\left(\frac{p(E_{i+1}(q)+1)}{2}\right).
\end{aligned}
$$

To prove this, reduce two adjacent copies at the very front. $T_{i+1}T_{i+1}$ gives $[T_i]_{2p}$. If the prefix already reduced to $C_x$, then $C_x T_{i+1}$ appends $p x$ copies of $T_i$ to its argument. Giving it the next $T_{i+1}$ produces $[T_i]_{p(x+1)}$. If p is even this length is even. If p is odd then n is odd, the base towers are odd, and the same induction on i and then q proves every x odd. This proves both integrality and termination by descent to smaller i or smaller q at the same i.

| Rank | Numerical output |
|---:|---|
| 27834063 | $E_{n-1}(1)$ for $n\ge 1$ |
| 27834382 | $E_{n-1}(n/2)$ for positive even n |

For 27834382 at odd $n\ge3$, the final unpaired copy leaves $C_x T_{n-1}$, a single-binder right application with $p x$ operands. At one the result is $\lambda b.b\,b$. The other program at one gives $C_1 C_1=C_1$. Both give the identity at zero. These misses normalize.

## In what sense is this Ackermann growth?

Use a concrete comparison hierarchy on positive arguments
$$
H_0(t)=2t+2,\qquad H_{j+1}(t)=H_j^{[t]}(2).
$$
For $n,p\ge2$ we have $E_i(q)\ge H_i(q)$. The base is the tower bound. At each higher level the starting argument is at least two, and each new argument to the previous level is at least the last answer. All these maps are increasing by induction.

For completeness every primitive recursive function is bounded by some fixed $H_j(t)$ with $t=\max(3,\text{inputs})$. The initial functions satisfy the bound. Levels increase and $H_{j+1}(t)\ge H_j(H_j(t))$ since $H_j^{[t-2]}(2)\ge t$. This handles composition. A primitive recursion of at most t steps from an initial value bounded by $H_j(t)$ costs at most $H_j^{[t+1]}(t)$, bounded by $H_{j+1}(H_{j+1}(t))$ since $H_{j+1}(t)\ge 2t+2$. This handles recursion.

Now $H_{n-1}(1)=H_{n-3}(H_{n-3}(2))\ge H_{n-3}(n)$ for large n, using strict increase in level at argument two. Both records therefore dominate every primitive recursive function. For the even-only program compare at the previous even input t against the primitive recursive function $\max(f(t),f(t+1))$.

An upper comparison also follows directly. With $s=n+q+4$, take $D_0(s)=2^{s^2}$ and $D_{i+1}(s)=D_i^{[2s+2]}(s)$. Then $E_i(q)\le D_{i+1}(s)$. For the tower, $n^u\le D_0(u)$ once $u\ge n$, and $2q\le 2s$. For the next level, start with budget s. Given current budget b bounding n, p and any previous answer x, each argument to the preceding level is at most $b(b+1)$, including the first argument p. Spend one application of $D_{i+1}$ to cover $n+4+b(b+1)$. A second application covers the answer by induction. There are q calls. Thus a diagonal of another explicit finite-level iteration hierarchy bounds both programs. No precise identification of a canonical ordinal index is needed here.

## A class closed under unrestricted application

The automatic proof forgets the parity calculation entirely. Define a finite tree grammar G up to β convertibility. Its constructors are

* $C_k$ for $k\ge1$,
* $K(A)=\lambda x.A$,
* $R_r(A_1,\ldots,A_k)=\lambda x y_1\ldots y_r.x\,A_1\cdots A_k$.

All children belong to G and are closed. Both r and the list length in the last clause may be zero. Every tree has a normal form by construction.

**Theorem.** Every nonempty left-associated word of G trees converts to another such tree. It follows by structural induction that arbitrary application trees over G normalize.

Process the first two trees in the word.

1. A head $K(A)$ drops the second tree and leaves A.
2. A head $R_r$ gives the second tree its k children, then discards up to r further operands. If there are fewer than r, save the leftover constant wrappers outside the eventual result.
3. A numeral followed by a numeral gives a numeral. A positive numeral followed by $K(A)$ gives $K(A)$.
4. A numeral followed by $R_r$ iterates the same frame. Two such frames compose by first giving the inner frame's children to x, then canceling its ignored arguments against the outer frame's children. Any surplus children are appended, any surplus ignored arguments become extra ignored arguments. The resulting frame has children drawn only from the originals. Induction gives this for any positive power.

For termination count top-level trees at each depth, comparing counts lexicographically from highest depth to lowest. Leaves have depth zero. In the first two rules a tree is removed in exchange for strictly shallower children. In the numeral rules the second tree's depth never increases and a leaf disappears. The original maximum depth thus suffices, even if an operation writes an enormous list. Once a singleton is reached, restore the saved wrappers.

In particular, $a\mapsto\lambda b.b\,a\,a$ maps G to G, and so does $a\mapsto C_n(\lambda b.b\,a)$ for positive n. Peeling the final transition exposes the arguments seen by the selector. The selector itself need not belong to G. This is the reason a prover can handle both programs before understanding the exact pair recurrence.

## How the search uses this theorem

The [implementation](../frames502.py) uses symbolic terms with independently quantified closed markers. N is a numeral of index at least 16, R is a zero-delay right frame with at least four N operands, and G is any grammar member. Input n is assumed at least 16 for this search only. The exact proofs above have their own smaller thresholds.

* Symbolic β contraction is capture-avoiding. Abstracting a closed subterm as G requires a constructor check or the application theorem. N applied to N gives N. N applied to R gives R. Positive powers preserve constant functions. Combining or extending a long right block keeps the R marker.
* If $B\,a\,b=a\,b\,A_1\cdots A_k$ with G children, $C_m\,B\,Y\,Z$ appends m copies of this block to $Y\,Z$. Try at most four explicit copies. Once a G value is reached, all remaining operands preserve G. With only N operands an N value stays N. The analogous rule for R uses four guaranteed operands.
* For $C_m\,F\,Y$, try up to four initial transitions. If the state is in G and $F\,G$ is proved in G uniformly, abstract the middle of the iteration and retain its last two transitions for the caller. A repeated symbolic state also gives an invariant. Equality here means equality of **sets** of possible representatives. The sizes of their inhabitants may keep changing. A second attempt can omit the G abstraction.
* For a residual power, follow up to sixteen transitions looking for a repeated symbolic state. On a repeat all later states lie in the cycle. Test the actual remaining suffix on **each** cycle state, recursing at most two levels. A cycle of size greater than one needs no guess about the residue of n.
* Besides G, normalizable terms include variables applied to normalizable arguments and abstractions over normalizable bodies. $C_m B$ for the B above normalizes by expanding to a right block under two binders. For $C_m B Y$ with Y in G the residual body is Y applied to a fresh variable then finitely many G arguments. Inspect Y. A numeral iterates a rigid variable, a constant returns a G tree, and a frame exposes a rigid head after any unused binders. Each case normalizes.
* A final test handles $C_m(\lambda a b.W)$ for applicative words W in a and b. Let U consist of normalizable terms sending every normalizable neutral argument to a normalizable neutral result. Neutral here means a variable-headed normal form. Neutral terms belong to U. A neutral term applied to U, or U applied to a neutral term, gives a neutral term. Assign a type U and b neutral. If W checks as neutral, the operator preserves U, so iterating from a fresh variable normalizes. This covers $W=a(b b)$ and $W=a b b$.
* A third leading binder excludes literal numerals, and an unused first binder excludes positive numerals. This `frame-shape` test alone does not establish normalization. Use it only at the root, never to close a branch of a cycle.

Every success besides `frame-shape` therefore permits full normalization on all inputs from 16 onward. This gives a computable bound on the record by evaluating the finite tail through any requested input and taking the maximum with a fixed constant for earlier successes. No uniform algorithm for discovering that early constant is claimed. For `frame-shape` the tail score is at most zero. A failed test or exhausted budget gives no verdict. These are mathematical proofs with an executable search, without machine-checked formalization.

## Replay

From the repository root run `python3 -B frames502.py`. The script checks the ranks against BLC enumeration, prints matching rows, rejects a self-application loop and verifies the three 65,536 answers by [rigid-variable evaluation](../ait_replay.py). On the saved 955 it finds nine grammar proofs, two additional normalization proofs and twelve orbit proofs. Independent coverage can overlap other methods.
