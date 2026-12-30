# 552. A 90-bit enumerator from a one-argument continuation

[Shorter addresses](551-wire.md) · [Recurrence bound](554-density.md) · [Quotation compiler](../fold552.py) · [Open identities and tests](../test_fold552.py) · [The 93-bit construction](499-shorter.md) · [Paper on the original compiler](531-enumerator.md)

~~~text
000101010110000000010111100101111011001011000000001011110100111010000011000011011000101010

I x       = x
K x y     = x
S x y z   = x z (y z)
F g t x   = g (g t (x S K)) (λa.a x)
U n       = n F I n n
~~~

Expand the definitions literally. Only the closed source U is charged. The input is a Church numeral $C_n=\lambda f x.f^{[n]}x$. Use full normal-order β reduction without η. Only a literal $C_j$ scores $j$. Write $R(N)$ for the largest score through input $N$, initially $-1$, ignoring divergent and nonnumerical answers.

**Theorem.** For every closed λ-term P we can effectively compute a positive integer $n$ such that $U C_n =_\beta P$. The number of digits of $n$ is at most linear in the size of a prefix SK program for P. Consequently $R$ eventually dominates every total computable function and has the Turing degree of the halting problem.

The new step deletes the unused argument of the right child in [499](499-shorter.md). This saves three source bits. We lost the old way to manufacture K. A search on a free variable recovered that capability, at the price of a larger arithmetic payload in the input.

## The fold still chooses a program

Let $Z=C_0$, $L(x)=x\,S\,K$ and $D(x)=\lambda a.a\,x$. Read a binary word from left to right with 0 for L and 1 for D. Write $V_w(x)$ for the result. Starting at $C_n$, let $x_i$ be the value of the $n$-digit word for $i$ with leading zeroes. Then

$$
U C_n =_\beta C_n\,x_0\,x_1\cdots x_{2^n-1}.
$$

Indeed $F^{[j]}I$ applied to $t,x$ appends to $t$ all depth-$j$ descendants of $x$ in order. At zero this is $I\,t\,x=t\,x$. At the next step the left subtree is appended before the right.

The left edge is unchanged from [496](496-fold.md). We recall why two zeroes turn $C_n$ into I for $n\ge7$. If $a_0=u$, $a_1=v$, $a_{i+2}=a_i\,a_{i+1}$, then $(S^{[j]} K)u v=_\beta a_j$ by induction using $S f u v=f v (u v)$. At $u=S,v=K$ the sequence is $S,K,Z,K Z,I,Z,Z,I,I,\ldots$. Additional zeroes follow the cycle $I,Z,K,S,\lambda a b.a b a,I$. For $n\equiv4\bmod 5$, $n\ge9$ we obtain $x_0=K$ and $x_1=D(Z)$.

Thus $C_n K(D(Z))$ discards $x_2$ through $x_{n+1}$ and $D(Z)$ turns the next leaf into the operator. We have

$$
U C_n =_\beta x_{n+2}\ Z\ x_{n+3}\cdots x_{2^n-1}.
$$

There are exactly $2^n-n-2$ unwanted arguments, including Z. We will arrange for $x_{n+2}$ to erase precisely this many.

## Rediscovering K

Each word below expresses an identity on a **free** $x$, so we can substitute arbitrary terms, even ones that diverge. In the word column letters stand for the earlier words. They are concatenated left to right.

| Name | Word | Operation on $x$ |
|---|---|---|
| $T$ | `110` | $\lambda a.a\,x\,(K a)$ |
| $J$ | $T\,T\,0$ | $x\,S$ |
| $P_s$ | $1\,J$ | $S\,x$ |
| $W$ | $T\,P_s\,0$ | $x\,Z$ |
| $V$ | $T\,1\,P_s\,W\,0$ | $x\,K$ |
| $B$ | $1\,V\,P_s$ | $\lambda a b.x(a b)$ |

Here is the whole calculation. First $T(x)=S(D x)K$. Applying $T$ twice and appending $S,K$ gives $S(T x)(K S)K=(T x)K S=x S$. Thus $P_s(x)=(D x)S=S x$. For $W$ we get $S(T x)S K=(T x)K(S K)=x Z$.

The crucial move is to use $Z$ as a source of the identity, since $Z K=I$. The penultimate row gives

$$
S(D(T x))Z S K=(D(T x))S(Z S)K
=S(T x)I K=(T x)K(I K)=x K.
$$

Consequently $B(x)=S(K x)$. This lets us push a whole application after recursively pushing its two children. If $b$ is a prefix SK program with A for application, expand S, K and A to $J,V,B$ respectively. Induction on the tree gives $x\,b^\ast$ for any continuation $x$, where $b^\ast$ denotes the represented term.

The discovery search used breadth-first extension by zero and one with β normalization and duplicate elimination. To keep the queue small we tried retaining states with a bare occurrence of $x$ and the special state $S x$. This is a heuristic. The short proof above and the tests independently check the identities.

## An address without a residue search

The open identity `11100` is $T(D x)S K=S(D x)(K S)K=x$. The open reset `111010100` is `1110` followed by `10` twice and a zero. The first four digits give $\lambda a.a(D x)(K a)$. Each `10` appends one more $K a$ inside that abstraction. The last zero gives $S(D x)(K S)(K S)(K S)K=S S(K S)K=I$.

Insert the five-digit identity in the reset and in two push instructions. The following explicit table results.

| Operation | Digits | Length |
|---|---|---:|
| Reset header | `11111001010100` | 14 |
| S | `1101100` | 7 |
| K | `111001101111011001101110110000` | 30 |
| A | `111011110011101100110111011000011101100` | 39 |

The header has binary value 1 modulo five. Each push word $w$ satisfies $2^{|w|}+[w]\equiv1\bmod5$, so appending it preserves this residue. Write $E(b)$ for the concatenated push words, and let $m$ be the binary value of header followed by $E(b)$. Set $n=m-2$. Then $n\equiv4\bmod5$ and $n$ exceeds the length of the word. The chosen leaf is at index $m=n+2$. Its leading zeroes may leave an arbitrary term. The reset turns it into I and the remaining pushes give $b^\ast$.

## Paying for the entire suffix

Use the [string quotation and SK abstraction of the paper](../paper/93/address.py). Data for a word is a right fold of its letters represented by three projections. The empty representation is $Z$. Each letter $d$ adds $\lambda t f.f\,d\,(t f)$ with $d$ replaced by its projection. Let $Q(w)$ be the prefix SK source for that data. It concatenates a fixed prefix for each letter and an end marker. Let

$$
w(a,b)=\texttt{AAA}\ a\ Q(a)\ Q(b)\ b .
$$

Construct a closed term T taking two data arguments and a value z. It rebuilds the binary value $m$ of header followed by $E(w(a,b))$. Start at zero and append each bit $d$ by $v\mapsto2v+d$. Process header and AAA, then fold the first string with the raw letter actions, then fold both strings with the quoted letter actions and append each end marker, then fold the second string raw. This procedure uses only fixed strings and folds on its two input data values. Finally T computes

$$
(m\ \mathrm{pred}\ ((\mathrm{pred}(\mathrm{pred}\ m))\ \mathrm{double}\ C_1))\ K\ z
=_\beta K^{[2^{m-2}-m]} z.
$$

Only **after** fixing T, take $a$ to be its SK code. Let $b$ be the target's SK code from ordinary bracket abstraction without η. Use $w(a,b)$ in the address calculation. The three application markers make the selected leaf act as T applied to its own code as data, the target code as data and the actual target. The output is $K^{[2^n-n-2]}P$, which erases the entire suffix, leaving P. This includes targets without a weak head. No self-interpreter or oracle occurs inside T.

The [explicit compiler](../fold552.py) produces a fixed T with 44,307 SK nodes. The binary length of its address is exactly

$$
79\,024\,610 + 1879\,\#A(b)+1755\,\#K(b)+1617\,\#S(b).
$$

This follows by counting the lengths of the raw and quoted expansions per letter. Subtracting two cannot change the digit count because the header starts with two ones. The fixed cost of the earlier [93-bit compiler](531-enumerator.md) was 26,859,266 digits. Here saving three bits of source roughly triples that overhead for these two implementations. The [direct receiver in 551](551-wire.md) eliminates most of this cost by changing how the leaf reads data.

## Records and checks

For any total computable $g$, compile a fixed routine computing $1+\max_{i<2^{k+1}}g(i)$ on a binary-built numeral $k$. Its SK description has $O(\log(k+2))$ nodes, so its address has at most $k$ digits for every sufficiently large $k$. Its output beats $g$ on the whole interval $[2^k,2^{k+1})$. For the Turing degree, compile a program returning its halting time as a numeral if it halts. Its record at that address is a bound on the time if it exists. In the other direction a halting oracle decides which of finitely many numeral searches succeed.

~~~sh
python3 -B -m unittest -v test_fold552
python3 -B fold552.py --blc 0010
~~~

The tests check the source length, open identities, finite folds, selector offsets, arithmetic, symbolic SK traces on small quotation inputs and the **79,033,495-digit binary address** of the identity. The SHA-256 of those ASCII digits without a newline is `e06ff1fe1119498fa69e18e50c5f4dd0237b410b8c7e2b243a9fda58b5c71540`. The tests do not expand the corresponding Church numeral or evaluate the original fold at this address. The proof is mathematical, without a Lean certificate, global minimality result or claim of historical priority.
