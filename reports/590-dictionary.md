# 590. A dictionary whose instructions read themselves

[Compiler and checks](../dictionary590.py) · [The original 90 bits](552-fold.md) · [Earlier stack transport](551-wire.md) · [Counting argument pairs](583-relay.md)

Can one instruction double as a readable description of itself? Yes. Here every word for an instruction has two properties. Read normally, the word performs its work on **any** input. Add eight to its binary value, and the changed word erases that input and returns a unique tag. Even if the prefix of a program diverges, its next instruction can be read in isolation.

We use this to give a compiler for the original 90-bit enumerator that writes the target **once** and the controller **once**. Neither appears in a separate quotation. The program running at the selected leaf reads all the instructions backwards from its neighbours, including the very instructions that built it. They tell it the exact length of the residual argument stack.

## The source and result

~~~text
I x       = x
K x y     = x
S x y z   = x z (y z)
F g t x   = g (g t (x S K)) (λa.a x)
U n       = n F I n n

000101010110000000010111100101111011001011000000001011110100111010000011000011011000101010
~~~

Count the literal expanded source and supply the Church numeral $N=C_n=\lambda f x.f^{[n]}x$ for free. Use β conversion without η and full normal order for normalization. Write $Z=C_0$, $L x=x S K$, $D x=\lambda c.c x$.

**Theorem.** For every closed term P described by a prefix SK tree p, the [compiler](../dictionary590.py) produces an input n such that $U\,C_n=_\beta P$. This includes targets without a weak head. With the implemented controller the exact binary length of n is

$$
2\,934\,758 +54\,\#A(p)+45\,\#K(p)+27\,\#S(p).
$$

Here A denotes application. The original enumeration theorem is [552](552-fold.md). Our contribution is the neighbouring-leaf readout and its use to eliminate quotation.

## The dictionary

Apply the digits of a word to a value x from left to right with 0 for L and 1 for D. Each instruction consists of a body followed by a 15-digit tag. Each body inserts a five-digit open identity 11100 into a word from [552](552-fold.md#rediscovering-k). The positions tune the arithmetic residue.

| Instruction | Body | Tag | Normal action | Tag after adding 8 |
|---|---|---|---|---|
| H | 11100111010100 | 111001111001100 | $I$ | $I$ |
| A | 111001110111101100110111011000011101100 | 111011111001000 | $\lambda a b.x(a b)$ | $Z$ |
| K | 110111101100110111011011100000 | 111011110011000 | $x K$ | $K$ |
| S | 110111100100 | 111011100111000 | $x S$ | $S$ |

All four tags alone return x. Each tag plus eight still fits in 15 digits, so the addition leaves the body untouched. The last column gives the resulting **constant action** of the changed tag on a free x. The [finite check](../dictionary590.py) establishes all twelve identities by normalizing the open expressions. Substitution then gives the equations for arbitrary terms, without requiring their normalization.

The tag values themselves are ordinary untyped functions. Using K for true and Z for false, three tests suffice to select a continuation.

| T | $T\,I\,I\,K\,I$ | $T\,Z\,I\,S\,K$ | $T\,Z\,Z\,S\,K$ |
|---|---|---|---|
| I | Z | Z | Z |
| Z | Z | Z | K |
| K | Z | K | K |
| S | K | Z | K |

These are direct substitutions. Test the columns from left to right, returning the S, K or A continuation at the first true result and H if all are false.

## Locating the code

Let B be the fixed closed reader constructed below. Concatenate the blocks for H followed by the prefix program A, the SK tree for B and p. Denote the resulting binary integer by m and set $n=m-2$. The complete H block has residue 1 modulo five. For each of the other blocks of length h and value w, $2^h+w\equiv1\bmod5$. Thus $n\equiv4\bmod5$. The header starts with two ones, so subtracting two preserves the digit count.

On the n-bit path for m, leading zeroes can leave an arbitrary state. H resets it to I, then A and the two subtrees produce $B\,P$ by induction on the prefix program. Write $x_i$ for the value reached from N by the n-digit spelling of i. The [selector calculation](552-fold.md#the-fold-still-chooses-a-program) gives
$$
U N=N x_0\ldots x_{2^n-1}=x_m\,Z\,x_{m+1}\cdots x_{2^n-1}.
$$
Indeed the unrolled fold appends every leaf in order. At this residue $x_0=K$ and $x_1=D Z$, so the numeral throws away n leaves and the surviving $D Z$ supplies Z to $x_m$. The reader thus starts with P, Z and the residual leaves. It has no numerical input.

## One probe per instruction

Suppose we know the low $\ell$ digits of m and their value v. Write $u=2^\ell$. The next unknown instruction ends immediately before these digits. Ask for the leaf at offset
$$
d=9u-v-1,\qquad
m+d=\left(\left\lfloor m/u\right\rfloor+8\right)u+(u-1).
$$
The final $\ell$ digits become ones. Before them the unknown tag has eight added to it. Hence $x_{m+d}=D^{[\ell]}T$ for the corresponding constant T. Applying this leaf to $\ell$ copies of I removes all the D wrappers. This uses only $D t\,I=t$.

If the symbol is an ordinary instruction of length h and value w, put
$$
\ell'=\ell+h,\quad u'=2^h u,\quad v'=v+wu.
$$
The increase in probe offset is
$$
d'-d=u\left(9(2^h-1)-w\right)>0.
$$
To reach the next probe we therefore ignore exactly $d'-d-1$ operands. This works even if every intervening leaf diverges. At the initial state $(0,1,0)$ the first offset is eight. At all probes $u\le m$, so $m+d\le10m<2^n$ for these addresses. Each step reads a complete block from the right, and the first H reached is the beginning of the program.

At H let a denote the integer value of its whole block. We know
$$
m=v+au,\qquad n=m-2,\qquad m+d+1=(a+9)u .
$$
The remaining stack has exactly $2^n-(a+9)u$ operands. Ignoring these returns P with nothing left over.

## The reader is itself a lambda term

For $k\ge0$ use $E^k q=C_k K q$ to ignore k arguments. Let $\Delta x=x x$. The following describes the expression compiled by the code. Each variable standing for a number in this display carries a Church numeral.

~~~text
B p          = E^8 (Δ R 0 1 0)
R r ℓ u v y  = dispatch (ℓ (λt.t I) y) stop next_A next_K next_S

next_symbol  = E^(u·(9·(2^h−1)−w)) (r r (ℓ+h) (u·2^h) (v+w·u)) I
stop         = E^(2^(v+a·u−2)−(a+9)·u) p
~~~

Here R is inside the scope of p. Each symbol has fixed h and w. The eight initial erasers discard Z and seven leaves. Each ordinary branch supplies I itself to pay one eraser immediately, leaving exactly the desired gap. The next actual argument is the next probe y. Self-application resumes the reader with the updated numbers. Because dispatch applies a Church boolean to two branches, only the chosen branch needs to reduce.

The [implementation](../dictionary590.py) compiles this directly to SK. Multiplication by a constant k uses $\lambda f.u\,(C_k f)$, addition of $ku$ to v uses $u\,(C_k\,\mathrm{succ})\,v$, and $2^n$ is n doublings of one. Subtraction is iteration of Church predecessor. Fixed constants are built by adjoining binary digits. There is no circular dependence on the spelling of B. Only after constructing B do we concatenate its code and the target. Any sufficient collection of such blocks with a common bounded increment, distinguishable reset values and strictly increasing probe offsets admits the same readout.

## Checks and limitations

~~~sh
python3 -B dictionary590.py --check
python3 -B dictionary590.py --blc 0010 --readback --output address.bits
~~~

The first command normalizes the open instructions, changed tags and tests, then checks the arithmetic on all 1,093 words of up to six ordinary symbols. The second command replays the arithmetic probes of the complete emitted address. The fixed controller takes 64,909 SK nodes. For AASKK, the identity, the 2,934,983 ASCII digits of n without a trailing newline have SHA-256 `e093f059f722d91bbf7d29827deae235614d036523e2da9500a2d7d45f35e413`.

This is a proof by open β identities and induction, with finite checks. No full Church input of this size is constructed. The controller still skips enormous gaps and performs enormous arithmetic. [551](551-wire.md) has a shorter address for the identity. The value here is that the executing instruction stream can supply its own data, with one query per symbol and no quoted copy. The method retains the 90-bit source size. Arbitrary unknown prefixes before H would invalidate the final count.
