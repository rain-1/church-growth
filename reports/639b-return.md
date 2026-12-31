# 639b. A third call turns the jump into a numeral

~~~text
37.13772261  0001011000011010000001100101101110110
             λm.m (λx.x x) (λa b.b (b m a))
~~~

Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost and use full normal-order β reduction including under binders without η. Only a literal numeral up to renaming earns an index. Brackets mean iteration and $[a]_p=\lambda z.a^{[p]}z$. Fix even $n\ge10$. Write $G a b=b(b M a)$, $U=G G$, $W_i=G^{[i]} G$ and $w=n^{n+1}$.

**Theorem.** Inside the second square of the source, $W_2^{[3]}M$ reduces to a Church numeral. The first call builds a power of U. The second runs a counter down to two and jumps to an enormous even height. After that, the *parity* of the height suffices to finish.

## What the square does to a numeral

Use the [ordinary towers of 635](635-square.md#the-power-table). Height zero means any numeral N of even index at least four. A bare tower $X_i=G a$ at height i has an ordinary parent a of height $i-1$. Powers $P_i=[X_i]_p$ keep the same height, with p even and at least four. A pure tower has bare constructors all the way down to a numeral. The same letter in two class assertions can describe different terms.

First, for every even $r\ge4$,

$$ U^{[r]}N\in P_t \quad\text{for some odd }t\ge3. $$

Indeed, on $C_s$ the first two U calls give $[G]_v$ and a bare tower of height $2v-1$, with $v=s n^s$. The third gives a power of height $2v-2$. Each further call on a power above two drops the height by one. At height two, write $P_2=[X_2]_q$ and $P_2 M=C_z$. The new height $z-q-1$ is odd and at least $n+1$, by [the pair estimate and jump theorem](635-square.md#the-jump). Thus every subsequent step flips parity and no step descends below two.

## An entire class has the same next answer

**Return rule.** Let $x=[X_i]_p$ at any even height $i\ge8$, with $X_i=G a$ and **bare** parent $a=X_{i-1}$. Then $W_2 x$ reduces to a numeral.

Put $x M=C_r$. By the pair estimate, r is even and at least four. Unfold the first of the p copies in $x([U]_r)$.

$$ W_2 x = X_i^{[p-1]}\Big(U^{[r]}\big((U^{[r]}M)a\big)\Big). $$

The inner stack of U calls gives $P_t$ of odd height at least three. In $P_t a$ the first $X_t$ acts on a bare tower of height $i-1$. By the [bare argument calculation](635-square.md#the-jump) the answer has height $i-2$ or $i-4$. Both are even and at least four. The second $X_t$ therefore gives N by the opposite-parity row of the power table. All remaining copies come in pairs on N.

Now the outer stack of U calls also starts from a numeral. It produces another power at **odd** height at least three. The first of the remaining $p-1$ copies of $X_i$ gives N by opposite parity. The last $p-2$ preserve N in pairs. This proves the rule. The cutoff eight keeps the count-sensitive height-two case out of both parity tests.

## The instance that actually occurs

From [635](635-square.md#where-the-source-uses-the-jump),

$$ W_2^{[2]}M=U^{[w]}((U^{[w]}M)U)\in P_{z-q-2} $$

on a **pure** tower, with $q,z$ from the last visit to height two. The pair estimate gives $z\ge n+q+2$. Thus the height is even and at least n, so the return rule applies. The descent of [621](621-strip.md#how-to-get-trapped) visits $W_3^{[2]}M$, which exposes $W_2^{[w]}M$ and hence this third call.

This is an internal return. Starting the next three calls at a different numeral changes the iteration count to $s n^s$ while the M inside G remains fixed. No argument here guarantees the same lower bound on the height after that countdown. The unrestricted score of the whole program is open.

~~~sh
python3 -B -m unittest test_square635 test_square639b
~~~

[The tests](../test_square639b.py) check the open β identity, both possible bare heights, the parity transitions and the minimum jump. They use the product rules of 635. The unbounded induction is handwritten.
