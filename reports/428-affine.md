# 428. One adjacent swap buys a power of more than $3\cdot10^{76}$

These two closed programs have 49 BLC bits each. Use the same self-application and the same number of occurrences of every variable. Move a across **one** adjacent b.

~~~text
P(B) = (λu.u u) (λx.x (x B))

babb   B = λa b c.b (a (b (b c)))
       0100011010000110011000000001110011110011100111010
bbab   B = λa b c.b (b (a (b c)))
       0100011010000110011000000001110011100111100111010
~~~

Both normalize. Let L and H be the respective lengths of their full unshared β-normal forms in BLC bits, without η. **Computer-assisted result**

$$
 H > L^{3\cdot10^{76}} .
$$

These were already known to finish below Melo. This is a fixed-input separation. No claim about the asymptotic order of the corresponding functions follows. The new ingredient is a way of putting prices on a finite normalization proof even when writing down the price in binary is infeasible.

## Exact binary orders

For each source in [427](427-composition.md) with a finite call proof, the number below is exactly $\lfloor\log_2 S\rfloor$, where S is the number of bits in its normal form. Thus $2^e\le S<2^{e+1}$. Each entry is an exponent.

~~~text
k=3  aba    454399656400
k=2  babb   2402844322378
k=2  bbab   74619743500687935289400069054364860096086774989784964151018487637661374018707759823272452
~~~

Direct integer comparison gives $e_H>3\cdot10^{76}(e_L+1)$. Thus $H\ge 2^{e_H}>2^{3\cdot10^{76}(e_L+1)}>L^{3\cdot10^{76}}$. The larger answer still fits comfortably below [Melo's lower bound](413-bridge.md).

## Why an ordinary cache loses the price

A [finite application table](https://github.com/rain-1/lambweh/blob/02892ad/reports/100-call-table.md) remembers a closure's code and captured value shapes. A rigid variable applied to zero or more already normalized arguments is a neutral. All such neutrals have the same shape. The evaluator can append a normalized operand to a neutral, but never branches on its contents.

This is why a little table can prove that a giant answer exists. Two calls with equal input shapes can return neutrals with very different sizes. Remembering the first return's size would be unsound. Instead remember **how the size depends on the neutrals supplied**. The [concrete prices from 424](424-price.md) become symbolic.

## The two coefficients that compose

Give each neutral occurrence inside a value shape a distinct slot, traversing captured environments in order. Even two occurrences of the same subshape get separate slots. An actual argument can later supply the same thing twice. For an incoming normalized neutral i let

* $p_i$ be its BLC length at the current depth,
* $r_i$ be the number of its variable occurrences referring to binders outside that neutral.

Installing it under d new binders costs exactly $p_i+d r_i$. Each outside reference pays one more bit per binder, while internally bound indices stay fixed. A symbolic output has a fixed cost C and one pair per input slot, with $m_i$ the number of copies and $s_i$ the sum of their extra depths. Its size and surviving external reference count are

$$
 C+\sum_i(m_i p_i+s_i r_i),\qquad \sum_i m_i r_i .
$$

Here all introduced binders inside the output have already been closed. A captured neutral within a returned closure is represented at its creation context, before any unreduced lambda body is opened. Use a separate row for each such neutral. A closure itself incurs no syntax cost until read back.

Suppose an outer row uses one intermediate slot with pair $(m,s)$ and that slot uses an original input with pair $(n,t)$. Substitution gives

$$
 (mn,\ mt+sn).
$$

Indeed each of the m copies brings the original depth sum t, and each outer shift affects n occurrences. Add m times the intermediate constant to the outer constant. Add contributions across slots. No subtraction or division is needed.

## Rules and correctness

1. An input slot is its own row with pair $(1,0)$. Looking up a variable selects the stored value. A lambda stores its code and the prefix of the environment required by its indices. Its neutral rows are the concatenation of the captured rows.
2. To evaluate an application, compute both input shapes and their rows. A cached application summary has separate slots for the function and operand. Substitute both arrays of rows using the composition rule. On a miss with a closure head, construct the summary by evaluating its body on identity rows with the operand first in the environment.
3. For a neutral head, keep its row, add two bits for application and add the quoted operand row. The result remains a neutral. Quoting a neutral alone keeps its row unchanged.
4. To quote a closure, apply it to a new neutral slot x and quote the result. The body row is relative to the inside of the new binder. Eliminate x by adding $2m_x+s_x$ to the constant, since its variable starts at index one and costs two bits. Add two bits for the binder. For every other slot replace $(m,s)$ by $(m,s+m)$. This last correction moves the old arguments one level deeper. For instance, quoting $\lambda z.y$ charges the outside y one extra bit.

Induction on the completed calls and quotations proves the row interpretation for **every** concrete representative of the input shapes. The variable and closure cases merely move slots. The neutral and lambda cases count exactly the syntax described above. Inlining an already completed entry is valid by the substitution identity. Only completed summaries are reused. At the closed root there are no input slots, so the remaining constant is the desired unshared length. In particular the calculation never equates the number of cached nodes with the output size.

## Finite arithmetic for an enormous integer

[The evaluator](../affine_price.py) first requires a replayed full-mode `finite_calls` proof. It rebuilds the summaries and bounds every nonnegative integer by $[l,h]2^q$. For multiplication multiply endpoints and add exponents. For addition align at the larger exponent, shifting the smaller mantissas right with floor and ceiling respectively. A shift larger than the precision plus one can be capped there, since even the largest possible upper mantissa then contributes less than one unit. After each operation discard low bits of both endpoints with outward rounding and add the discarded width to q. Positivity makes the enclosure inductive.

Return a binary order only when the lower endpoint is positive and both endpoints have the same binary order. Otherwise the interval is inconclusive. The script runs the three estimates at both 512 and 768 bits of mantissa precision and checks the gap inequality.

## Replay and limits

~~~sh
python3 -BO affine_price.py ../lambweh
~~~

Use [Lambweh at 02892ad](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7). Both precisions give the exponents above. The same code agrees with literal normal-order readback on all 360 closed sources through 17 bits and the 30 sources of [427](427-composition.md) through 49 bits that finish within 30,000 transitions of that reader. Five-bit arithmetic tests exercise rounding and rejection of an ambiguous exponent.

Two precisions test the same implementation. The literal comparisons are independent small controls. The general argument is handwritten, with executable checks and no Lean claim. The number of neutral slots can itself explode. Failure to build a table or to bound its price is inconclusive. The next question is whether one can summarize whole families of these rows as k varies.
