# 499. A 93-bit program whose record beats every computable function

> **Follow-up.** [The paper](../output/pdf/enumerator-93.pdf) and [note 531](531-enumerator.md) give an explicit arithmetic program for the 93-bit decoder, check two complete symbolic address traces and prove a bound on gaps. The original account below records the earlier construction.

Change the continuation in [the 94-bit fold](496-fold.md) to use its **second** argument. This saves one more bit. The price is a longer compiler. Here is the full source.

~~~text
000101010110000000010111100101111011001011000000001011110100111010000011000000110111000101010

U = λn.n (λg t x.g (g t (x (λu v w.u w (v w)) (λu v.u))) (λa b.b x)) (λu.u) n n
~~~

Give U the free Church numeral $C_n=\lambda f x.f^{[n]}x$, and use full normal-order β reduction without η. Only a literal $C_k$ scores k. Let $R(N)$ be the largest score through input N, starting at $-1$ and ignoring divergent and nonnumerical inputs.

**Theorem.** For every closed λ-term P we can effectively construct n with $U C_n =_\beta P$. The bit length of n is linear or less in the size of an SK expression for P. Consequently R eventually dominates every total computable function and has the Turing degree of the halting problem.

This is a constructed upper bound, separate from [the census](495-unrouted.md). The [unrestricted census through 34](302-census.md) and this construction put the minimum size of a program with a record beating every computable function in **[35, 93]**. We do not know that the shortest such program admits an interpreter proof.

## What one bit changes

Use $I=\lambda x.x$, $Z=C_0$, $K=\lambda x y.x$, $S=\lambda x y z.x z (y z)$. The two child operations are
$$
L(x)=x\,S\,K,\qquad H(x)=\lambda a b.b\,x.
$$
Write $V_w(x)$ for following the digits of w left to right with 0 for L and 1 for H. Let $x_i=V_w(C_n)$ for the n-bit expansion w of i with leading zeroes.

The fold lemma of [496](496-fold.md) applies unchanged. Starting with I, each application of the step replaces appending one argument by appending its left and right subtrees in order. Consequently $U C_n$ reduces to $C_n\,x_0\,x_1\cdots x_{2^n-1}$. On $n\equiv4\bmod5$, $n\ge9$, we have $L^2(C_n)=_\beta I$ and L follows the five-cycle $I,Z,K,S,\lambda a b.a b a,I$. In particular $x_0=K$ and $x_1=H(Z)$.

The prefix $C_n K(H(Z))$ discards $x_2$ through $x_{n+1}$. Our new $H(Z)$ discards $x_{n+2}$ and takes $x_{n+3}$ as operator. Thus
$$
U C_n =_\beta x_{n+3}\,Z\,x_{n+4}\cdots x_{2^n-1}.
$$
The selected index moved by one. The number of unwanted arguments is still $2^n-n-3$.

## Discovering a compiler

We need to implement the old Jot instruction $B(x)=\lambda a b.x(a b)$ in the new alphabet. Search with **a free variable x**, normalizing after every instruction. Finding an equality in this open term proves it for every substitution, even if the substituted program diverges. [The search](../fold499.py) produced
$$
V_{\texttt{1011100110000}}(x)=_\beta B(x).
$$

Here is a short check by hand. Put $D x=\lambda a.a x$. Reading `10` gives $K x$. Reading `1100` gives $D x$, since $H(Hx)S K=K(Hx)$ and $(K(Hx))S K=H x K=D x$. Thus `111001100` gives $D(D(H x))$. Two more zeroes turn this into $S x$,
$$
D(D(H x))\,S\,K\,S\,K
=_\beta (S\,(D(H x))\,K)\,S\,K
=_\beta S\,(H x)\,(K S)\,K
=_\beta H x\,K\,((K S)K)
=_\beta S\,x.
$$
Combining `10` and `11100110000` therefore gives $S(K x)=B(x)$ as required. Zero already agrees with Jot. Replace every one in a standard word w by the thirteen digits above to get v.

## An address without a fixed-point assumption

For each of 25 possible pairs (binary value mod five, length mod five) we need a prefix that starts with one and takes I back to I. The finite check enumerates words through length 14, keeps the first such witness for each pair and verifies all 25 by β reduction. With m the length of v, choose the prefix q with residues
$$
[q]\equiv(2-[v])\,2^{-m},\qquad |q|\equiv 2-m\pmod5.
$$
Here square brackets on words mean binary value. Prepend four more copies of `10100` to q, then append v, obtaining u. The extra blocks have value and length both zero modulo five and fix I. They ensure u is long enough. We have $[u]\equiv2$ and $|u|\equiv2$. Set $A(w)=[u]-3$. For $n=A(w)$, $n\equiv4$ and $n-2-|u|$ is a nonnegative multiple of five. Exactly two leading zeroes and those extra five-cycles put the selected entry at $J_w(I)$, using the [standard Jot operations](492-universal.md). The binary length of n is at most $34+13|w|$.

Now use [the self-description argument](496-fold.md) with **this A**. Let $q(T)$ denote the standard Jot push code for a λ-term T. Let $Q(a)$ push the Church numeral with binary representation `1` followed by string a, using repeated doubling and optional increment. For strings a and b define
$$
w=\texttt{111}\,a\,Q(a)\,Q(b)\,b,\qquad s(a,b)=2^{A(w)}-A(w)-3.
$$
These are total computable operations on strings. Fix a λ implementation C that returns $C_{s(a,b)}$ on their numerical encodings. Take $T=\lambda d p z.C\,d\,p\,K\,z$, $a=q(T)$ and $b=q(P)$. Decoding w at I now gives T its own code as data, the code of P as data and P itself. It produces $K^{[s(a,b)]}P$. All the unwanted arguments are discarded and the result is β-convertible to P. No interpreter for T is required by C.

## From sparse addresses to all cutoffs

Fix any total computable g. Use the λ-term computing $1+\max_{i<2^{k+1}}g(i)$ at k. Giving k in binary by fixed doubling routines produces an SK expression of length $O(\log(k+2))$, including the fixed code for g. The resulting address has at most k bits for all sufficiently large k. By cutoff $2^k$ the record therefore already beats g throughout $[2^k,2^{k+1})$. For the Turing degree, choose P to return a machine's halting time if it halts. A query to R at its address bounds that time if it exists. Conversely a halting oracle decides the finitely many searches for numeral outputs below any cutoff.

Run `python3 fold499.py --discover`. It recovers the open-term instruction, checks the exact 93 bits, checks the selection with distinct free operands, verifies all padding residues and tests the compiler on short words. The proof uses λ-representability for C. We have not emitted C as a compiled payload or run the gigantic resulting inputs. The record is noncomputable because of the scoring convention. The individual evaluations remain partial computable. No external priority or Lean verification is claimed.
