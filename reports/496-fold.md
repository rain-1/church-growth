# 496. A 94-bit universal fold

The [157-bit program](492-universal.md) makes a stream of programs and picks one. We can save **63 bits** by removing the stream, its selectors and the code that traverses it. Apply all the programs directly to one another.

~~~text
0001010101100000000101111001011110110010110000000010111101001110100000110000001110111000101010

I x       = x
K x y     = x
S x y z   = x z (y z)
F g t x   = g (g t (x S K)) (λa b.a x)
U n       = n F I n n
~~~

Expand the definitions literally. Only the closed source U is charged. Supply $C_n=\lambda f x.f^{[n]}x$ and use full normal-order β reduction without η. A literal $C_k$ scores k. Let $R(N)$ be the greatest score seen on inputs through N, initially $-1$, ignoring both divergence and nonnumerical normal forms.

**Theorem.** There is an effective map from each closed λ-term P to a positive input n such that $U\,C_n$ is β-convertible to P. The binary length of n is at most linear in the length of an SK program for P. Consequently R eventually exceeds **every total computable function** and has exactly the Turing degree of the halting problem.

This is a construction independent of the census. It lowers our upper bound on the minimum program size to **94 bits**. The [unrestricted census through 34](302-census.md) supplies the lower bound 35. No claim of optimality or historical priority is intended.

## First trick. The input selects a word by erasing its predecessors

On any x define two child operations
$$
L(x)=x\,S\,K,\qquad H(x)=\lambda a b.a x.
$$
For a word w apply L on a zero and H on a one from left to right, writing $V_w(x)$ for the result. For $0\le i<2^n$, write $x_i=V_w(C_n)$ where w is the n-bit expansion of i including leading zeroes.

We have
$$
U\,C_n =_\beta C_n\,x_0\,x_1\,\cdots\,x_{2^n-1}.
$$
Indeed $F^{[j]}I$ applied to t and x appends to t, as successive arguments, all the depth-j descendants of x in lexicographic order. At zero this is just $I\,t\,x=t\,x$. One more F appends the left subtree then the right one. Use $j=n$ and $t=x=C_n$.

Here is why the input can do all three jobs. Write $Z=C_0$ and $M=\lambda a b.a\,b\,a$. Two zeroes erase a large numeral,
$$
L^2(C_n)=(S^{[n]}K)\,S\,K =_\beta I\quad(n\ge7).
$$
In fact $(S^{[j+1]}K)u v=(S^{[j]}K)v(u v)$. The answer at depth j is therefore entry j of the sequence starting with $u,v$ and continuing by $a_{i+2}=a_i a_{i+1}$. With the chosen S and K the sequence is
$$
S,\ K,\ Z,\ K Z,\ I,\ Z,\ Z,\ I,\ I,\ I,\ldots
$$
A further run of zeroes travels around the five-cycle
$$
I\ \xrightarrow{L}\ Z\ \xrightarrow{L}\ K\ \xrightarrow{L}\ S
\xrightarrow{L}\ M\ \xrightarrow{L}\ I.
$$

Take $n\equiv4\pmod5$, $n\ge9$. The first two words therefore give $x_0=K$ and $x_1=H(Z)=\lambda a b.a Z$. The prefix $C_n K(H(Z))$ skips precisely the n arguments $x_2,\ldots,x_{n+1}$. Then $H(Z)$ consumes $x_{n+2}$ and $x_{n+3}$ to leave $x_{n+2}Z$. Thus
$$
\boxed{U\,C_n =_\beta x_{n+2}\,Z\,x_{n+4}\,\cdots\,x_{2^n-1}.}
$$
This has selected the desired program. It still has **$2^n-n-3$ unwanted arguments** including the initial Z.

## A shorter instruction set

The old Jot operation on a one bit was $B(x)=\lambda a b.x(a b)$. The new H saves four bits in the source. It can still make B. Apply `110010` to x. The initial `110` gives $S(H(x))=\lambda z y.y x$. The next zero gives $K x$. The final `10` gives $S(K x)=B(x)$. All these steps use β alone. Write $E(w)$ for the substitution of `110010` for every one in the original Jot word w. Then $V_{E(w)}(x)=_\beta J_w(x)$ using the original [Jot interpretation](492-universal.md).

## A small padding calculation

We want to prescribe $x_{n+2}=J_w(I)$ for an arbitrary finite word w. Write $[w]$ for its ordinary binary value, with the empty word valued at zero. Prepend a short string to $E(w)$ to make a word u starting with one, with
$$
|u|\equiv2,\qquad [u]\equiv1\pmod5,\qquad V_u(I)=_\beta J_w(I).
$$
Set $n=[u]-2$. Then $n\equiv4$ and $n-2-|u|\equiv0$ modulo five. The n-bit word for $n+2$ has two initial zeroes to turn $C_n$ into I, followed by some number of whole five-cycles, followed by u.

The two padding blocks `1000` and $E(\texttt{1010})$ each return I to I. In the first, `10` gives $S I=\lambda a b.b(a b)$, the next zero gives $K(S K)=K Z$, then the final zero gives I. In ordinary Jot the prefix `10` gives Z and the last `10` sends Z to I.

The expanded word $E(w)$ has value zero modulo five because both codewords do. Let $m=|E(w)|$. Use j copies of `1000` first, then k copies of $E(\texttt{1010})$, then $E(w)$. The first block adds three to the residue since $16\equiv1$ modulo five. Choose $6\le j\le9$ making $3j2^m\equiv1$. The second block has length 14, so **two** copies preserve the value modulo five. Choose the unique even $0\le k\le9$ making $4j+14k+m\equiv2$. The resulting u has length at most $162+6|w|$ and at least 24, so $n\ge |u|+2$ as required.

Call the resulting input $A(w)$. In particular A is an explicit computable function independent of the semantics of w.

## Second trick. Let the selected program work out its own address

For any closed term T, let $q(T)$ be a Jot **push** code, meaning that $J_{q(T)}(x)=_\beta x T$ for every x. The [compiler in note 492](492-universal.md) uses `11100` for K, `11111000` for S and `1` followed by the two push codes for an application. Bracket abstraction suffices for arbitrary λ-terms. These are β identities. The result can therefore be used even on a program that fails to normalize.

Encode a string a as the integer $\langle a\rangle=[1a]$, retaining leading zeroes. Write $Q(a)$ for a push code for $C_{\langle a\rangle}$. Its length is linear in $|a|+1$. Start with zero and apply a fixed doubling or double-and-add-one routine per binary digit of `1` followed by a. All these are fixed syntactic operations. Define
$$
W(a,b)=\texttt{111}\ a\ Q(a)\ Q(b)\ b,\qquad
s(a,b)=2^{A(W(a,b))}-A(W(a,b))-3 .
$$
Here juxtaposition concatenates strings. The function s on encoded strings is total computable. It uses no interpreter for a or b. All we require is arithmetic and manipulation of the digits. Use any Church implementation D of this arithmetic, so $D\,C_{\langle a\rangle}\,C_{\langle b\rangle}=_{\beta} C_{s(a,b)}$. Inputs zero can be assigned a default value.

Now define
$$
T=\lambda d p z.D\,d\,p\,K\,z.
$$
Only **after** fixing this term take $a=q(T)$ and $b=q(P)$. There is no circular definition. T need not contain its own source. The word $W(a,b)$ supplies it as the first numerical argument.

Indeed the three application markers give
$$
J_{W(a,b)}(I)=_\beta T\,C_{\langle a\rangle}\,C_{\langle b\rangle}\,P
=_\beta K^{[s(a,b)]}P .
$$
Use the input $n=A(W(a,b))$. By construction the selected word $x_{n+2}$ gives exactly this value. Each of the remaining $s(a,b)$ arguments consumes one K without requiring any evaluation of the argument. We are left with P. This also handles divergence, since β-convertibility preserves existence of a normal form by confluence. No bound on how long this takes is suggested.

## Why the record wins at every sufficiently large cutoff

The overhead in bits of n is $O(1+|q(P)|)$ since the code a of T is fixed and Q is linear. For any total computable g, use a fixed program computing
$$
h(k)=1+\max_{i<2^{k+1}}g(i).
$$
Compile the application of that program to k, supplying k in binary by the same doubling trick. The resulting push code has length $O(\log(k+2))$, so the input n has at most k bits for all sufficiently large k. At **every** cutoff $2^k\le N<2^{k+1}$ we then have $R(N)\ge h(k)>g(N)$.

For the degree claim, supply P simulating a given machine instance and returning its halting time as a numeral if it halts. With an oracle for R we can bound the time by the record at the constructed n and decide halting. In the other direction a halting oracle decides the finitely many searches for numeral outputs through any cutoff. The individual λ calculations are partial computable. The operation of taking a record while ignoring failures is essential.

## Replay and limitations

Run `python3 -m unittest test_universal496` or `python3 universal496.py`. The [checker](../universal496.py) verifies the exact source against the 94 bits, compares the fold with explicit expansions through depth five, checks literal β identities for the bootstrap and tests the selector on distinct free variables. It also checks all 1,023 payload bit strings of length at most nine for the padding identity, tests the binary numeral compiler and the three nested application markers, and exercises suffix erasure with divergent dummy arguments.

The proof of representability of the arithmetic uses the standard computability theorem for the untyped λ-calculus. The replay does not construct an explicit D, evaluate a self-describing payload at its enormous address or verify the proof in Lean. The only program charged for the result is the fully explicit U. This is a theoretical upper bound and gives no evidence that 38-bit programs behave this way.
