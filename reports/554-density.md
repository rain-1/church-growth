# 554. How often does every program come back?

[The 90-bit enumerator](552-fold.md) · [The direct compiler](551-wire.md) · [Finite checks](../dense554.py) · [Earlier interval theorem for 93 bits](531-enumerator.md)

Take the source

~~~text
U = λn.n (λg t x.g (g t (x S K)) (λa.a x)) I n n
S = λf g x.f x (g x)
K = λx y.x
I = λx.x
~~~

Expand the definitions literally. Input n means the Church numeral $C_n=\lambda f x.f^{[n]}x$. For scoring use full normal-order β reduction without η. Only a literal numeral $C_j$ scores j. We can make a stronger statement about where the input selects a program, before scoring it.

**Theorem.** For every sufficiently large N, every closed target P with a prefix SK description of at most $\lfloor\log_2(N)/100000\rfloor$ nodes has an address n satisfying

$$
N<n\le N+6N^{13/24},\qquad U\,C_n\to_\beta^*P.
$$

Here an SK description may expand to a term reducing to P. The displayed reduction may take place under binders and stops at P up to renaming. It need not follow normal order. The threshold is uniform in those P. One can additionally prescribe any residue of n modulo any fixed positive integer coprime to ten, allowing the threshold to depend on the modulus.

In particular **each** such interval eventually contains both a genuine weak-head diverger and a numerical answer exceeding both $g(N)$ and $g(n)$ for any given total computable g. The threshold for this consequence depends on g. It says nothing about whether an earlier record is even larger.

The earlier [93-bit construction](531-enumerator.md) gave exponent $863/864$. The improvement comes from using the evaluation stack to transport data. Almost half of the digits of the new address can be prescribed in advance.

## Why the high digits cost twice

Recall the [direct compiler](551-wire.md). The path to leaf $m=n+2$ acts on an arbitrary x by reading 0 as $x\,S\,K$ and 1 as $\lambda a.a\,x$. We write $E(a)$ for a path pushing the SK tree a onto x, $W(a)$ for a path sending its letters as data with an end marker. The receiver T has SK tree a, the target has tree b, and d is padding. We can write the binary digits of m as

~~~text
p   RESET   E(a)   message(p)   W(a)   W(b)   W(d)   E(b)
~~~

The prefix p locates the address in the desired interval. The reset `111010100` erases its effect on the computation. But T must know the whole address to erase precisely $2^{m-2}-m$ arguments. We must tell T the prefix again. In the implemented direct compiler this second copy costs up to three path digits per original digit. We now show that **958 digits of completely arbitrary data fit in 1,131 path digits**. Only this first message changes. Its receiver will have a different, fixed SK tree a.

## A dictionary from six tokens

Use tokens `0`, `10` and $B_q=$ `110` followed by q copies of `10` and a final `0`, for $q=0,1,2,3$. These form a prefix code with lengths $1,2,4,6,8,10$. Reserve $B_4$ for the end of the message. Each block ends in `0` as a separate token, so every run of `10` tokens finds a following non-`10` token inside its block.

Why can the receiver tell these tokens apart? A group consists of j copies of `10` followed by one other token. Let $V=(K S)$. The following table lists the actual arguments applied to the receiver. An exponent in the table denotes that many consecutive copies of an argument.

| Last token | Arguments in order |
|---|---|
| `0` | $S,\ V^{[j]},\ K$ |
| $B_0$ | $K,\ (K K)^{[j]},\ S$ |
| $B_q$ with $1\le q\le4$ | $V,\ (K V)^{[j]},\ S,\ V^{[q-1]},\ K$ |

For a proof write $T_j(x)$ for the action of the j initial pairs. For every z, $T_j(x)\,z$ reduces to x applied to z and then to j copies of $(K z)$, by the open `10` law. This accounts for j in all rows. For $B_q$ alone the initial `1` binds x in $\lambda a.a\,x$. The rest is $q+1$ pairs and a zero. This gives $S\,x$ applied to $q+1$ copies of V and then K. For $q=0$ it reduces to $x\,K\,S$. For $q\ge1$ it starts with $S\,x\,V\,V=x\,V\,S$, giving the other row.

Here are all the tests needed to parse these arguments internally. They give K for the indicated positive and $Z=C_0$ for the indicated negatives. Each identity follows by substituting the allowed values of t.

| Positive | Negatives | Test |
|---|---|---|
| V | S, K | $t\,(\lambda u v.v K)\,(\lambda u v.K K)\,I\,I\,I\,K\,Z$ |
| S | K | $t\,K\,K\,Z\,I\,(K K)\,Z$ |
| S | $(K K),(K V)$ | $t\,(\lambda a b c d e.K)\,(K I)\,K\,I\,I\,Z$ |
| V | K | $t\,(\lambda u v.Z)\,(\lambda u v.K)\,I\,I$ |

At a group boundary use the first two tests. For an S group count V until K. For the other groups count arguments until S, then, only in the V case, count V until K. Thus the original path can be reconstructed exactly. $B_4$ stops the receiver before the first letter of $W(a)$. Importantly, the tests operate on λ terms received as arguments. They use no external syntax inspection.

## Counting the messages

Let $c_0=1$, $c_i=0$ for negative i. Count token sequences of exact digit length i by their first token.

$$
c_i=c_{i-1}+c_{i-2}+c_{i-4}+c_{i-6}+c_{i-8}+c_{i-10}\qquad(i>0).
$$

The small integer calculation [$\lfloor c_{1130}/2^{958}\rfloor=1$](../dense554.py) suffices. Interpret a block of 958 data bits as an integer, including leading zeroes. Unrank it among sequences of length 1,130 by trying tokens in the displayed order and subtracting the counts of skipped subtrees. Append the single `0` token. This costs 1,131 digits and closes any final run. On receipt, discard each block's last digit and rank by the inverse rule. This also handles a data block made entirely of zeroes.

Everything in this description can be done by a fixed closed term. For instance, within one block use a finite decision tree on the argument tests above. A completed branch appends the recovered 958 digits to the prefix accumulator and the 1,131 path digits to the message accumulator. Maintain both as folds for appending digit strings, retaining leading zeros. At a block boundary either recognize the stop group or enter the next block with its first group already decoded. The loop can use the same self-application as the receiver in [551](551-wire.md#a-receiver-inside-the-lambda-calculus). It takes a finite number of groups on each valid message. The decision tree would be extremely large. Ranking with counters is another implementation.

T next reads the three ordinary fields a, b and d. From the two accumulators and these fields it reconstructs m in the displayed order, including $B_4$. Only then does it use the eraser of [551](551-wire.md#why-the-address-can-contain-itself). Fix T before taking its code a. This avoids any assumption that a term can inspect its own syntax.

All steps can be taken as forward reductions. The word identities act on a free operand and so remain valid by substitution without reducing that operand. For SK abstraction the rules $[x]x=S K K$, $[x]M=K M$ for x absent, and $[x](M N)=S([x]M)([x]N)$ otherwise give a reduction back to the original abstraction. In the last case reduce under the binder, stopping before any newly created redex between the bodies. Thus one may leave the target untouched until every unwanted argument has been erased.

## Exact lengths and progressions

For a desired length k let
$$
s_k=958\left\lceil\frac{11k}{24\cdot958}\right\rceil .
$$

Take any $s_k$-digit prefix starting with one. The prefix and its repeated message, excluding the fixed stop group, occupy at most
$$
(958+1131)\left\lceil\frac{11k}{24\cdot958}\right\rceil
\le \left(1-\frac{13}{22992}\right)k+2089 .
$$

The target costs at most 35 digits per node including its data. Since $35/100000<13/22992$, any tree of at most $k/100000$ nodes leaves a linearly growing surplus for the fixed receiver, all delimiters and residue correction. It may take extremely large k before this pays for the receiver. With no additional congruence, the six-bit correction of [551](551-wire.md#every-length-and-every-prefix) fills every sufficiently large surplus.

More generally, prescribe $n\equiv t\bmod q$ with $\gcd(q,10)=1$. Require $m\equiv1\bmod5$ and $m\equiv t+2\bmod q$, one class modulo $M=5q$. Fix $h\ge3$ with $2^h\equiv1\bmod M$. Reserve $M-1$ consecutive slots of h digits each in the padding. A slot can be all zeros or start with `100` followed by zeros, both legal letter sequences in the data field. Fill excess space with zeros. Turning on a slot adds the same unit modulo M regardless of its position, because shifts by h digits have multiplier one and powers of two are invertible. Turning on zero through $M-1$ slots attains every residue. Subtracting two from m preserves the prefix and length because of the reset following p.

## From prefixes to intervals

Suppose N has k binary digits. Partition the k-digit numbers by their first $s_k$ digits. Choose the next complete block after the one containing N, using the first block at $k+1$ digits if necessary. Its width is at most twice the current width since $s_k$ is nondecreasing. Hence every address in that block satisfies
$$
0<n-N\le3\cdot2^{k-s_k}\le3\cdot2^{13k/24}<6N^{13/24}.
$$

Our target size limit is within the available budget in either block. This proves the theorem.

For weak-head divergence choose $\Omega=(\lambda x.x x)(\lambda x.x x)$. Its only reduct is itself. Confluence excludes a leading lambda in any reduct of the corresponding application. For a high score let j be the digit length in the chosen block and compile the fixed routine $h(j)=1+\max_{i<2^j}g(i)$. A total computable function on naturals has a Church implementation, for instance by simulating successive machine configurations until a halting state and returning the numeral result. Building the argument j by doubling and appending bits takes $O(\log j)$ SK nodes, which fits the linear budget eventually. Both N and n are below $2^j$. The normal order theorem gives a literal numeral above both requested values.

## What was checked

Run `python3 -B dense554.py`. [Transcript](551-replay.txt). It checks the integer inequality, open group identities through seven run lengths, all discriminators, small progressions, every short dictionary through length twelve and a 103-block round trip with the full dictionary. The mathematical argument supplies the fixed receiver and induction for arbitrary lengths. The denser receiver has not been compiled to SK or verified in Lean. The smaller [direct receiver](../wire551.py) has a working end-to-end address compiler and a symbolic replay. No claim is made that $13/24$ is optimal.
