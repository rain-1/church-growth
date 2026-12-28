# 380. What the extra copy buys at 79 bits

> **Follow-up.** [381](381-one.md) formally proves the last two comparisons. [382](382-interleave.md) settles the comparisons with 76 and 77. [384](384-shared.md) improves the 82-bit reference below.

**Handwritten result.** For the four particular closed programs below, in order of source size, the lengths of the full normal forms satisfy

$$
\boxed{N_{79}<N_{80}<N_{81}<N_{82}}.
$$

This places the 79-bit two-copy program below the 82-bit feedback program, a comparison left open in [375](375-flat.md). The 81-bit term in the [ledger](../results/short-hydras-source.csv#L489) gives a candidate intermediate lower bound. The comparisons here are mathematical arguments. The Lean proof in [379](379-feedback.md) starts at 82 versus 83.

## Four sources

Use full β-normalization without η and count unshared BLC bits. Write $C_n=\lambda f x.f^{[n]}x$, where brackets denote iteration. Each result is a literal numeral $C_p$ costing $5p+6$ bits. Application associates left. Expand the definitions in place.

~~~text
K = λg a b y.y g   a b y
H = λg a b y.y g g a b y
P = λm.m K m m m m

79   (λm.m H m m m m) C₂
80   (λm.m m m K m m m m) C₂
81   (λm.m m K m m m m) C₃
82   (λm.m P m) C₂
~~~

The 80- and 82-bit terms are the [wiki entries](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions). The 81-bit literal is

~~~text
010001010101010110100000000001010101101111011101101010101010000001110011100111010
~~~

## Why one bit can buy eleven levels

Let $A_1(h,n)$ denote the output index of $(K^{[h]} C_n) C_n C_n C_n$. For positive a, $C_a C_b$ reduces to $C_{b^a}$. The 80-bit clock is $(C_2 C_2) C_2=C_{16}$ up to β. The 81-bit source removes one application of m, saving four bits, and adds one iteration to the bound numeral, costing five. Its clock is $C_3 C_3=C_{27}$. It also raises the seed and the three trailing numerals to three.

Here is the quantitative justification that both changes help. On integers $x\ge2$ put $g_n(x)=x^n$, $A_n f=f^{[n]}$, and write

$$
 V_{0,n}(B) f(x)=(B^{[n^x]}f)(x),\qquad
 V_{j+1,n}(B)f(x)=((V_{j,n}^{[x]} B)f)(x).
$$

[The interpretation of K](174-third.md) gives, for $h\ge1$,

$$
 A_1(h,n)=(V_{h-1,n}(A_n)g_n)(n).
$$

Indeed $K C_n B f C_x$ reduces to $C_{n^x} B f C_x$. Each higher K uses $C_x$ to iterate the preceding transformation x times. This proves normalizability by induction at the three argument types, even when n and h differ.

Work with strictly increasing functions above or equal to successor, and operators on them that are pointwise inflationary and order preserving. Compare operators pointwise on these functions. Every transformation V preserves the operator class and its order, increases the supplied operator weakly, and is nondecreasing in n. At level zero, each further iteration increases the function weakly. Evaluating at a larger x increases both the count and the final argument, with strict increase from the latter. At the successor level the same argument applies to iteration on operators. Induction comparing paired iterates proves the assertion about n. In particular $V_{j+1,n}\ge V_{j,n}$ since at least one iteration is available. These facts apply also to $A_n$ and $g_n$ as n increases. So $A_1(h,n)$ is nondecreasing in h and strictly increasing in n, using strict increase in the final argument.

Thus $A_1(16,2)<A_1(27,3)$. For the 82-bit program let $b=A_1(2,2)$. It gives $A_1(b,b)$. Already

$$
 b\ge(V_{0,2}(A_2)g_2)(2)=g_2^{[16]}(2)>27,
$$

since three squarings reach 256. This proves the last two inequalities.

## The exact 79-bit calculation

Put $M=C_2$, $S=H M$. The 79-bit source has this opening.

$$
\begin{aligned}
 (H S) M M M &\to_\beta^* M S S M M M\\
 &\to_\beta^* S (S S) M M M\\
 &\to_\beta^* M M M (S S) M M M\\
 &\to_\beta^* ((S S)^{[16]} M) M M .
\end{aligned}
$$

The doubled occurrence of g changes the clock in two distinct ways. With the same conventions on functions and operators, define

$$
 R(B)f(x)=(B^{[2^{2^x}]}f)(x),\qquad
 Q(B)f(x)=((R^{[2^{f(2)}]}B)f)(x).
$$

Then the 79-bit answer has index $(Q^{[16]}(A_2)g_2)(2)$. Indeed $S B f C_x$ opens to $C_x M M B f C_x$, giving R. But $(S S) B f C_x$ opens to $f M M S B f C_x$. The prefix $f M M$ computes the numeral for $2^{f(2)}$, which iterates S on B. Thus Q inspects the supplied function at **two**, even when the ultimate argument is much larger. These interpretations use directed reductions on represented inputs as in 174. R and Q preserve the same operator class and order, since raising f also raises the count in Q, and R is inflationary. All the indicated iterations are finite.

## Two comparisons of clocks

Write $V_j=V_{j,2}$ and $D f(x)=f^{[x]}(x)$. For $B\ge D$, every $B f$ at least doubles its input. Iterating this gives

$$
 (B^{[2]}f)(t)\ge t2^t,\qquad
 (B^{[3]}f)(x)\ge 2\cdot 2^{f(2)}.
$$

For the second inequality use two iterations of $B^{[2]}f$ from x. Its first value is at least $f(2)$, and the next is at least that value times two raised to that value.

**First clock.** We claim $R(B)\le V_0^{[2]}(B)$. Let $T=V_0(B)$ and $z=(T f)(x)$. We have $z\ge2^x$ since there are $2^x$ applications of B. Therefore

$$
 (R(B)f)(x)\le(B^{[2^z]}f)(z)=(T f)(z)
 \le (T(T f))(x)\le(V_0(T)f)(x).
$$

Here $T\ge D$ pays for two calls of $T f$.

**Second clock.** We claim $Q(B)\le V_1^{[2]}(B)$. Now let $T=V_1(B)$ and $z=(T f)(x)$. Since $T\ge V_0(B)$ and $2^x\ge4$, the three-application bound gives $z\ge2\cdot 2^{f(2)}$. The first comparison can be iterated because all operators continue to dominate D. Hence

$$
 (Q(B)f)(x)\le ((V_0^{[z]}B)f)(z)=(T f)(z)
 \le(T(T f))(x)\le(V_1(T)f)(x).
$$

This time $V_1(T)\ge V_0(T)$ supplies the last inequality. Both arguments increase the count and the final argument together.

Finally $A_2\le D$ on this domain, so $Q^{[16]}(A_2)\le V_1^{[32]}(D)$. Conversely $V_1(A_2)\ge V_0(A_2)\ge D$ since $2^{2^x}\ge x$. For every j, $V_{j+1}(B)\ge V_j^{[2]}(B)$ throughout the domain. Thus

$$
 V_{15}(A_2)\ge V_7(A_2)\ge V_1^{[64]}(A_2)
 \ge V_1^{[63]}(D)>V_1^{[32]}(D).
$$

The strict step follows because for $B\ge D$, $V_1(B)f\ge B(B f)> B f$ on inputs at least two. Apply both sides to $g_2$ and 2. This proves $N_{79}<N_{80}$.

## What to try next

The last estimate spends 32 calls of $V_1$. The 76-bit wiki program uses $V_3(A_2)$, and the 77-bit one uses $V_{2,3}(A_3)$. The estimate leaves both comparisons with the 79-bit program open. The exact dependence of Q on $f(2)$ is a possible way to sharpen it. For an 82-bit challenge to the feedback term, a useful search would allow the result of a small program to set the next clock as well as the next seed.

These comparisons order four selected sources. They give no maximum below 83 bits, and the 81-bit candidate has no established priority.

## Reproducible source check

Run this from the repository root in Python. The finite check verifies the source selection, round trips the BLC and counts the [376](376-short.md) grammar through 82 bits. It does not evaluate the outputs or verify the handwritten inequalities.

~~~python
from cg_independent87 import parse, encode, wiki
import csv
rows = list(csv.DictReader(open("results/short-hydras-source.csv")))
for bits,c,n,h in [(79,2,2,2),(80,1,2,16),(81,1,3,27),(82,1,2,2)]:
    r = next(r for r in rows if r["shape"] == "direct" and
             [int(r[k]) for k in ("bits","d","c","n","iterations")] == [bits,3,c,n,h])
    t = parse(r["blc"])
    assert encode(t) == r["blc"] and len(r["blc"]) == bits
    print(bits, wiki(t))
counts = [r for r in csv.DictReader(open("results/short-hydras-count.csv"))
          if int(r["bits"]) <= 82]
print([sum(int(r[k]) for r in counts) for k in ("total","numeral")])
~~~

The counts are 122,890 sources and 39,741 numerical sources. The four de Bruijn expressions are

~~~text
79 (\1(\\\\144321)1111)(\\2(21))
80 (\111(\\\\14321)1111)(\\2(21))
81 (\11(\\\\14321)1111)(\\2(2(21)))
82 (\1(\1(\\\\14321)1111)1)(\\2(21))
~~~
