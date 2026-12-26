# Which side of the application was repeated?

In [round four](../results/strict42-round4.csv), rows 314 and 316 at 42 bits differ in where they repeat a function. Moving the repetition changes the numerical domain. Row 316 is always numerical. Row 314 is numerical at zero, one and every even input, and fails at **every odd input from three onward**.

Use full β-normalization up to α-renaming, without η. Write $M=C_n=\lambda f x.f^{[n]}x$, $K x y=x$, $Z=C_0$, and brackets for composition powers. All positive verdicts use direct checks on zero and one. For $n\ge2$ an application tree in M is a numeral of index at least n with n's parity, by $C_p C_q=C_{q^p}$. Call these numerical letters.

## The pairing lemma

Start at a numerical letter $X_0$ and use the same r and s at every step for a fixed input,

$$X_{i+1}b=b^{[r]}(X_i^{[s]}).$$

Allow a final binder in the spelling, $X_{i+1}b c=(b^{[r]}(X_i^{[s]}))c$. In the calculations below the intermediate answer is convertible to an abstraction, so unfolding under c gives the displayed rule by β. The [checker](../pairing42.py) reads positive fixed repetitions and numerical letters as counts. It uses only their parities.

Take any one of these regimes.

* r is even.
* s is even.
* Both are odd and all starting numerical indices are odd.

Let N range over numerals of index at least two, restricted to odd indices in the third regime. At each positive level i distinguish N and a positive power $X_{i-1}^{[q]}$ with $r(q+s)$ even. In the third regime q is odd. A single $X_i$ **interchanges the two descriptions**. They need not be disjoint at the first level.

For $N=C_p$, the first direction is $X_i N=X_{i-1}^{[s p^r]}$. In each regime the new exponent satisfies the condition. In the reverse direction, at level one the calculation involves only numerical powers. Otherwise

$$
X_i(X_{i-1}^{[q]})
=X_{i-1}^{[rq]}(X_{i-1}^{[s]})
=X_{i-1}^{[rq-1+rs]}(X_{i-2}^{[s]}).
$$

The second equality opens just one copy at the lower level. The remaining count is odd. The lower induction starts on its predecessor description and ends at N. All numerical arithmetic preserves the odd restriction where needed.

## A sign change under a binder

Both programs build height n and supply two copies of M.

| Row | Update on a and b | $(r,s)$ |
|---|---|---|
| 314 | $\lambda c.b(b a)c$ | $(2,1)$ |
| 316 | $b(\lambda c.a(a c))$ | $(1,2)$ |

After the first operand the operator is $X_{n-1}^{[s n^r]}$. An even count sends M to a numeral. An odd count at $n\ge3$ ends at a positive power of $X_{n-2}$. The latter cannot be a numeral. To see the shape, apply the power to a fresh variable f inside its binder. In the plain version the head is f with arguments and there is only one initial binder. In the expanded version there are two binders and f has **at least two arguments**. This follows by induction on the copies. Each new copy applies the preceding function to at least one operand, supplying the trailing binder of the preceding expansion when present, then adds a new final binder. Further applications preserve the neutral head. Neither shape is possible for a Church numeral. This argument also applies if the clocks themselves unfold to longer repetitions.

The rejection rule uses input three alone. The prefix for row 314 can be checked with `observe` from [negative42.py](../negative42.py). A second proof of its failure at three comes from the [residue evaluator](256-residue.md).

## Insert a constant

Rows 269 and 270 use respectively $(r,s)=(1,n)$ and $(n,1)$. Their suffix is $M,(K M),M$. After the first operand we have $X_{n-1}^{[k]}$ with $k=s n^r$. The first copy on $K M$ gives M. If k is odd the remaining count is even, giving a numeral, and the final M is safe. If k is even, the remaining count is odd and gives a predecessor power with **even** exponent $s p^r$ since either s or the numerical index p is even. This power on the final M is numerical by pairing, or directly at height zero. In the even-input regime used by the checker all numerical indices stay even. A numerical letter may replace each M independently.

## Repeat a word of appends

Row 99 uses $Y_0=M$, $Y_{i+1}=(R Y_i)^{[p]}$, $R a b=b a$, with $p=n$. It takes $Y_n M$, raises this operator to the nth composition power, then supplies Z. The checker allows independent homogeneous clocks for the height, the block length, any outer powers and the numerical seed and argument.

For even p prove jointly that $Y_i$ sends numerals to numerals and $Y_i Y_i$ is numerical. At a new level write $T=Y_i$. Two appends of T starting at a numeral give $T^{[k]}T$, numerical by the lower diagonal and column. The new diagonal starts at T and appends T exactly $2p-1$ times, by opening the first copy on itself. The first append gives $T T$ and the remaining number is even. This proves both properties. The final powered numeral fixes Z.

For odd inputs, use the same induction with odd counts. At each positive level an odd power sends an odd numeral to an odd power of its child, and an even power returns an odd numeral. For the new diagonal the first append on T gives $T T$ and the remaining $2p-2$ appends pair off. These pairs work since $T^{[k]}T$ for odd k starts with its diagonal, followed by an even number of copies. Thus the operand before Z is an odd power of a positive level, or a numeral. In the positive case the number of appends to Z is odd and at least three. They start $Z\to I\to T\to T T$, then pair off. The answer is numerical.

Run `python3 -m unittest test_round4_42` and `python3 census42_round4.py --transfer`. The pairing hypothesis omits even inputs with both repetition counts odd. A missing regime gives no universal positive conclusion. These are handwritten proofs with executable checks.
