# What does our fastest program do with a two?

Give our 37-bit champion the Church numeral **2**. It starts by making a **4**.

It uses that 4 to build four levels of functions. Call the answer from that calculation **z**. Now it builds **z levels of functions**. The first calculation has to finish before we even know how many levels the second one needs.

Then it raises 2 to the result.

The entire program is

```text
0100011001101000000101011011001101010

(λb. b (b b)) V
V = λt a. a t (a a) a
```

This is the [proved eventual winner through 38 bits](84-ceiling38.md) among programs that return a Church numeral on **every** Church input. There is a faster 41-bit example at the end of this essay. We have no exhaustive winner theorem at 41 bits.

## What counts as a win?

A Church numeral is a loop waiting for something to repeat. Write $C_n=λf.λx.f^n(x)$. On input $C_n$, fully β-normalize the result without η reduction. If the result is $C_y$, the score is $5y+6$ bits. Each copy of the function variable and its application costs five bits. The two binders and final variable cost six. We count the full tree without sharing.

We keep each program's best score so far, over inputs 0 through $N$. A strict win means a larger record at every sufficiently large budget $N$. A 38-bit program that always returns $C_{2^{256}}$ can make an impressive early showing. Eventually it never sets another record.

Throughout this essay we give the **index** $y$. Converting it to bits preserves every comparison. The formulas for the leaders below are for $n≥2$. Their increasing, unbounded tails eventually overtake any early exceptions.

## The climb, in five moves

Write $f^{[k]}(x)$ for repeated application of $f$, starting at $x$. For example, $f^{[2]}(x)=f(f(x))$. Plain powers of numbers are ordinary exponentiation.

| Program | What gets repeated? | Who chooses the count? |
|---|---|---|
| 28 bits | A loop of self-powers | The input $n$ |
| 32 bits | The same loop | The input raised to itself, $n^n$ |
| 33 bits | Construction of a stronger function | $n^n$ levels |
| 37 bits, fourth place | Construction of a stronger function | $n^{n^2}$ levels |
| 37 bits, first place | An entire hierarchy-building calculation | Each answer supplies the depth for the next call |

### 1. When a number eats a number

On positive inputs, $C_a$ applied to $C_b$ gives $C_{b^a}$. The order of the exponent matters. The outer numeral repeats the operation “take the $b$th iterate” exactly $a$ times, multiplying the iteration count by $b$ each time.

So the tiny program $λx.x\,x$ computes $F(x)=x^x$. Ask the input itself to repeat this operation and we get

$$G(x)=F^{[x]}(x).$$

At two we can still do the whole calculation on paper.

$$2 \longrightarrow 2^2=4 \longrightarrow 4^4=256.$$

The [28-bit leader](26-ackermann.md) computes $G^{[n]}(n)$. At two its first call gives 256. Its second call starts at 256 and performs **256 self-powers**. Even the number of operations in that second call would have been hard to guess by staring at the original 2.

The [32-bit leader](31-leaders.md) computes $G^{[n^n]}(n)$. At two it performs four calls of $G$. Both programs eventually lie strictly between Ackermann rows 5 and 6 in the convention of those reports. Both have a fixed number of nested loop definitions. They are primitive recursive.

### 2. A loop that writes the next loop

The [33-bit champion](39-diagonals.md), unbeaten through 36 bits, changes what the program constructs.

```text
(λb. b b) B
B = λt a. a a t a a
```

Fix the input $n$. Start with $B_0(x)=x^n$. Given one function, make the next one by

$$B_{j+1}(x)=x^{B_j^{[x^x]}(x)}.$$

The answer is $B_{n^n}(n)$. Every level has permission to run the entire preceding level over and over.

At input two, $B_0$ squares. To build $B_1(2)$, square four times, then use the answer as an exponent.

$$2\to4\to16\to256\to65536,\qquad B_1(2)=2^{65536}.$$

Now imagine the **second** call to $B_1$ inside the calculation of $B_2(2)$. Its input is already $2^{65536}$. The number of squarings it asks for is that number raised to itself. We still need $B_4(2)$.

This crosses a mathematical boundary. Every fixed row in the construction is primitive recursive. The program that selects row $n^n$ eventually beats **every** primitive recursive function. The [proof](53-ceiling.md) compares whole rows, so it never needs the decimal expansion of any large output.

### 3. Where the next four bits go

The [37-bit atlas](75-atlas37.md) has **ten** programs above the previous winner. Here are the most revealing positions, with ranks restricted to that edition.

| Rank | Law | What makes it interesting |
|---:|---|---|
| 1 | [4886 · V](66-feedback.md) | Starts the first hierarchy at $n^n$ and feeds the answers back |
| 2 | [4885 · U](66-feedback.md) | Repeats the last row of each hierarchy |
| 3 | [4884 · W](66-feedback.md) | Adds another exponentiation after the inner loop |
| 4 | [4883 · G660](42-tree-clocks.md) | Builds $n^{n^2}$ levels with an extra power at each level |
| 5 | [4882 · G595](71-seeds.md) | Builds the same number of levels with a simpler update |
| 6 | [4881 · G591](78-quadratic.md) | The count of copies of a function has a hierarchy of its own |
| 11 | [4876 · B](39-diagonals.md) | The 33-bit champion |

For fourth place, change the expression that supplies the depth from `a a` to `a (a a)`. The first gives $n^n$. The second gives $(n^n)^n=n^{n^2}$. At input three the level count jumps from **27 to 19,683**. Each level runs the level below it.

The other way to parenthesize the same three leaves, `(a a) a`, gives $n^{n^n}$. At three that is $3^{27}$. Why isn't this a higher entry? The corresponding program returns the identity at zero. That single input disqualifies it from this particular contest. The [zero-input test](42-tree-clocks.md) is a small Boolean calculation.

### 4. The three leaders all use the same outer program

```text
(λb. b (b b)) T

1   V t a = a t (a a) a
2   U t a = a (a t a) a
3   W t a = a t a a a
```

Read applications to the left. The difference between `b b` and `b (b b)` costs one application and one variable, four bits in all. The inner `b b` already constructs a hierarchy. The extra `b` gets that entire calculation as the operation to repeat.

To see why V wins, read its definition twice. First suppose $t$ is an ordinary numerical function $h$ and $a=C_y$.

| Fragment | Its job |
|---|---|
| `a t` | Make $y$ successive calls to $h$ |
| `a a` | Supply $y^y$ as the starting value |
| `a t (a a)` | Compute $h^{[y]}(y^y)$ |
| `a t (a a) a` | Raise $y$ to that result |

Now let $t$ be V itself. The thing repeated $x$ times in `V V` is the act of making the next function. Start from the numeral $C_{x^x}$, which acts on $C_y$ by giving $C_{y^{x^x}}$. This yields the exact numerical meaning of `V V`, which we call $D$.

$$
h_0(y)=y^{x^x},\qquad
h_{j+1}(y)=y^{h_j^{[y]}(y^y)},\qquad
D(x)=h_x(x).
$$

The parameter $x$ is fixed while building this one hierarchy. A new call to $D$ starts over with a new $x$.

Finally `V (V V)` repeats $D$ itself. Our champion is

$$\boxed{H(n)=n^{D^{[n]}(n^n)}}.$$

**Return to the two.** We can now write the whole answer as $H(2)=2^{D(D(4))}$. Inside $D(4)$ the seed is 256. The base row is $h_0(y)=y^{256}$. Just the first level at 4 gives

$$
h_0^{[4]}(256)=256^{256^4}=2^{2^{35}},
\qquad h_1(4)=4^{2^{2^{35}}}.
$$

That is only $h_1(4)$. We require $z=h_4(4)$. And now, for the first time, we know how many levels the second call builds. **It builds z of them.**

Why does U beat W? W appears to have the better last line, with an extra exponential. But two calls to a U row cover a call to the corresponding W row on the large-input tail. U gets $x$ calls to its last row and has enough left over to absorb W's extra powers. V beats both because their first hierarchy starts at $n$, while V starts at $n^n$. [The comparison proof](66-feedback.md#sorting-the-three) makes both margins precise.

### 5. How do you prove a win when you cannot print either number?

Use a simpler hierarchy as a ruler.

$$A_0(y)=y^2,\qquad A_{j+1}(y)=A_j^{[y]}(y).$$

These are the project's comparison rows, with a different indexing convention from the Ackermann rows above. Every primitive recursive function is eventually bounded by some fixed row. The three feedback diagonals satisfy

$$A_x(x)\le D(x)\le A_{2x+5}(x)$$

for sufficiently large $x$. Take **any** primitive recursive rule $p(n)$ for choosing a row. One call gives $z=D(n)≥A_n(n)$, eventually larger than $p(n)$. A second call gives $D(z)≥A_z(z)>A_{p(n)}(n)$.

This is why the enormous fourth-place clock loses. Even if you could replace its depth formula by any primitive recursive schedule you liked, two feedback calls would eventually beat the resulting row bound. The [37-bit](66-feedback.md#why-no-fourth-program-can-catch-them) and [38-bit](84-ceiling38.md) coverage arguments are the work needed to show the other programs fit under such bounds.

## What would you do with four more bits?

Here is a 41-bit program from the strict census.

```text
01000110011001101000000101011011001101010

(λb. b (b (b b))) V
```

Its numerical function is $J(n)=n^{H^{[n]}(n^n)}$. At two the answer is **$2^{H(H(4))}$**. The entire previous champion has become the operation inside a loop.

There is a stronger result. This program eventually outruns every one-feedback V program obtained by replacing `a a` with **any fixed accepted application tree** of copies of `a`, even if that tree has a million leaves. The starting expression can be as large as you please, provided you choose it once and keep it fixed.

[The proof and executable comparison rule](160-feedback-ladder.md) explain why. We can keep going every four bits. This is a lower bound at 41 bits. The question of the fastest program at that size remains open.
