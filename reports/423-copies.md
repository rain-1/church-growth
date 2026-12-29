# 423. When an infinite subterm must reach the head

**Feedback 114 and 261 diverge even at weak head.** [417](417-square.md) found an infinite β-path buried in a composition word. That gave full divergence by non-erasure. Here a numerical invariant shows that the actual weak-head evaluator must enter the recurring call. Use ordinary call-by-name β-reduction without η.

~~~text
114 0100010110000110110100001100000011110011100111010
    (λa.a (λb.b a) a) U₂

261 0100011010000101100001100001100000011110011101010
    (λa.a a) T
    T x = x K x
    K x = x U₁
~~~

Fix $m\ge1$ throughout a calculation. Put $D(x)=\lambda y z.x(y^{[m]}z)$ and $U=U_m=\lambda x.x(D(x))$. For the general statement take $K x=x U$ and $T x=x K x$. Words are compositions, outermost letter first. Letters are U, K, T and $D(w)$ for any nonempty word w. Use the actual lambda for a singleton. Composition on a fresh variable can always be flattened by β-reduction. The empty prefix acts as the identity on the expression following it.

## How many arguments does an operator borrow?

A summary $(d,g)$ of a word w guarantees that $w\,x$ with h additional arguments reaches x with at least $h+g$ arguments whenever $h\ge d$. The value of x is never inspected on this path. This is a sufficient bound.

| Letter | Demand d | Gain g |
|---|---:|---:|
| U or K | 0 | 1 |
| T | 0 | 2 |
| $D(w)$ | $1+d(w)$ | $g(w)$ |

For the last row, provide one operand y and obtain $w\,(x^{[m]}y)$. Peeling w exposes $x^{[m]}y$ with at least $h-1+g(w)$ arguments. The last application exposes x with one more. This works even for a million copies because only the outermost x must reach the head.

For concatenation, including the empty prefix with summary $(0,0)$,

$$
 d(uv)=\max(d(u),d(v)-g(u)),\qquad g(uv)=g(u)+g(v).
$$

First expose v's call by running u. The gain of u is now available when v starts.

## A lemma for opening boxes

A box word consists solely of D letters, allowing the empty word. Write $C\star v$ for the word obtained by applying the box word C to v, opening boxes from right to left. Each $D(u)$ replaces its argument w by $u\,w^m$ as a concatenation. This is a directed reduction under the remaining binder, valid on words.

If $d(C)\le h+1$ and $d(v)\le h+g(C)$, then

$$
 d(C\star v)\le h,\qquad g(C\star v)\ge g(C)+g(v).
$$

For $C=D(u)C'$ use the lemma on $C'$ at budget $h+g(u)$. The payload u itself costs at most h after removing its box. Each copy of the shorter result now fits, since all gains are nonnegative. At the empty word both claims are immediate. The saved unit is essential.

## A theorem for any number of copies

Suppose a word W has the factorization

$$
 W=L\,U\,A\,U\,B,
$$

where A and B are box words and every payload of a letter of B is itself a box word. L is arbitrary. If $d(W)\le h$, then **$U\,W$ with h extra arguments cannot reach weak head**.

Let $l=h+g(L)$ and $r=l+g(A)$. Reading the factors gives
$d(L)\le h$, $d(A)\le l+1$ and $d(B)\le r+2$. Define

$$
 Z=B\star D(W),\qquad V=Z\star D(Z),\qquad W'=A\star V.
$$

Here a lone D letter stands for a singleton word. By the payload condition Z is a box word ending in $D(W)$. Opening that last box gives W followed by copies of $D(Z)$. Every remaining opening prepends a word and repeats the current result a positive number of times. Thus $W'$ ends in W followed by one or more copies of $D(Z)$. It satisfies the same factorization condition, since Z is a box word.

Three applications of the lemma pay for this construction.

1. At budget $r+1$, $d(D(W))\le h+1\le r+1+g(B)$, so $d(Z)\le r+1$. Also $g(Z)\ge g(W)\ge2$ by the two U letters.
2. At budget r, $d(D(Z))\le r+2\le r+g(Z)$. Hence $d(V)\le r$.
3. At budget l we have $d(A)\le l+1$ and $d(V)\le l+g(A)$, giving $d(W')\le l$.

Unfolding the leading U and using the definitions gives

$$
 U\,W\to W(D(W))\to^* L\big(U\,(A\,(U\,Z))\big)
 \to^* L(U\,W').
$$

All additional operands remain available. Peel L to expose $U\,W'$ with at least l operands. The first step was forced. The [head-length lemma](407-relay.md) ensures the internal simplifications cannot increase finite head length. Repetition would give an infinite strict descent of natural numbers.

## Automatic entrance

[The evaluator](../copies49.py) starts after one β-step on each source, with zero reserve. It reduces compositions from right to left, charging each candidate call with the **outer** prefix's demand and gain. An unsupported position receives a disabled mark, propagated to all its subcalls. Such a position can still yield a finite word, but the search cannot use divergence there. For an ordinary application the operator has one more argument available while the operand starts disabled. In $T x$ the first call $x K$ has the extra operand x. A finite word calculation uses only the displayed β-identities. The mark and the separate argument calculation prevent drawing conclusions from an erased or suspended subterm.

| Probe | m | Letter operations to match | Available h | Required d | Gain | Lengths of L, A, B |
|---:|---:|---:|---:|---:|---:|---|
| 114 | 2 | 23 | 2,230 | 1 | 199 | 101, 0, 0 |
| 261 | 1 | 53 | 13 | 2 | 21 | 4, 1, 1 |

The available argument count is a proved lower bound after the surrounding operators are peeled. The search tracks it without constructing the stack. The infinite proof is handwritten. The matcher tries $1\le m\le4$ and bounded entrances. Exhaustion gives no verdict.

~~~sh
python3 -BO copies49.py
~~~

Together with [422](422-padding.md), among the final 23 feedback programs **nine diverge at weak head and fourteen reach a lambda**. All 23 lack a full normal form.
