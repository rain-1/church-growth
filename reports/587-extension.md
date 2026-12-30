# 587. One numeral in a progression unlocks every program

[Extension compiler](../extend587.py) · [The swapped 90 bits](586-shortfold.md) · [Residues two and three](588-first.md) · [Residues zero and one](589-first.md) · [Replay](587-replay.txt)

Two 90-bit programs have the same tree generator. Exchange the positions of the identity and the input in the call to that generator. The difference is visible even if we only ask where the identity occurs.

~~~text
I x       = x
K x y     = x
S x y z   = x z (y z)
G g t x   = g (g t (x S K)) (λa.a x)

U n       = n G I n n
W n       = n G n I n
~~~

Expand G, I, S and K literally. The original source U is

~~~text
000101010110000000010111100101111011001011000000001011110100111010000011000011011000101010
~~~

Supply a free Church input $C_n=\lambda f x.f^{[n]}x$. Use untyped β conversion without η, call by name for weak heads and full normal order for normalization. The identity I and $C_1$ are distinct. A progression always has positive step and infinitely many entries.

**Theorem.** Suppose some $n\ge9$ on a progression gives $U\,C_n=_\beta I$ or $U\,C_n=_\beta C_j$ for any $j\ge0$. For every closed lambda term P we can effectively produce a larger input N on **that same progression** with

$$
\boxed{U\,C_N=_\beta P,\qquad N\equiv n\pmod{2^n}.}
$$

There are infinitely many such N. We can make them arbitrarily large by requiring a multiple of the original step as the new step. There is also a whole subprogression on which U has no weak head.

So the set of numerical hits of U has a striking dichotomy on each progression. Either it has no hits from nine onwards, or the progression is itself a universal enumeration. In the latter case even deciding which entries return numerals is as hard as the halting problem. Indeed compile a program which returns zero if a machine halts and otherwise loops at the head. For the converse, normal-order reduction recognizes literal numeral answers. The same reduction gives hardness for weak-head and full normalization. The construction is uniform given a successful n and its answer type. On a promised progression one can also find such a witness by dovetailing reductions.

**Separation.** No whole progression of U can return I, or even consist entirely of Church numerals. In contrast [W can return any constant on a progression](586-shortfold.md), and can reproduce an entire Church-input program there. This rules out that indexed simulation property for U by choosing the constant-identity program. It is consistent with the earlier [full-normalization theorem](583-relay.md) for U, which places a computation beneath two lambdas.

## Where an answer is possible

The following two finite-prefix proofs close four residue classes of the actual U, including the small exceptions.

| n modulo 5 | Inputs below five | Every later input in that class |
|---|---|---|
| 0, 1 | I at both | [No weak head](589-first.md) |
| 2, 3 | $C_4$ at two and a one-binder expression at three | [No weak head](588-first.md) |
| 4 | No weak head | Contains the universal selector |

For input four, apply $C_4$ to leaves 0 through 11 of the literal depth-four tree. [Depth-three flow](562-front.md) excludes a weak head in 766 events. The [test](../test_extension587.py) checks this prefix. The remaining four operands cannot help.

In particular the n in the theorem must be four modulo five. Write $L x=x S K$, $D x=\lambda c.c x$, $Z=C_0$. Let $x_i$ be the value of the n-digit binary spelling of i starting at $C_n$, with 0 for L and 1 for D, most significant first. At this residue the [fold and selector calculation](552-fold.md#the-fold-still-chooses-a-program) gives

$$
U\,C_n = C_n\,x_0\,x_1\cdots x_{2^n-1}
       = x_{n+2}\ Z\ x_{n+3}\cdots x_{2^n-1}.
$$

Indeed $x_0=K$, $x_1=D Z$, so n unwanted arguments disappear. The equality is between terms, even when some of the leaves diverge.

## Copy the end of one computation into the middle of another

Put $B=2^n$ and choose a large positive **even** multiple p of five. We will take $N=pB+n$. The larger enumeration chooses position $N+2=pB+(n+2)$, exactly the same offset inside a block of B leaves. It supplies the same Z. We only need to make the seed of that block $C_n$.

Take the common parent of blocks p and $p+1$ to be
$$
y=\lambda s c.c\,C_n\,b
$$
for a term b to be fixed later. This parent is reached by the path for $p/2$ padded to $N-n-1$ bits. Its left child is $L y=C_n$. Every leaf of block p now agrees with the corresponding old leaf. Thus the new computation is precisely
$$
(U\,C_n)\ z_0\ z_1\ z_2\ \cdots\ z_{R-1},
\qquad R=2^N-(p+1)B .
$$
Here $z_i$ names the stack **after** the copy, starting at block $p+1$. Its first B entries are the depth-n descendants of $D y$. This is why a completed answer at one address can become an operator at another.

The right child gives a second independent readout. Direct substitution yields
$$
L(D y)=S y K,\quad L^2(D y)=y S(K S)K=S b K,\quad
L^3(D y)=b\,S\,(K S)\,K .
$$
Write $E t=K t$. Each extra L removes two leading erasers, provided there are two left.

### The old answer was I or a positive numeral

Choose $b=E^{[R+2n-4]}P$. In the first three L steps three erasers disappear. The next $n-3$ steps remove $2(n-3)$ more. Thus
$$
z_0=L^{[n]}(D y)=E^{[R-1]}P .
$$
For I the other $R-1$ operands are all erased. For a positive numeral $C_j$, the expression $C_j\,z_0\,z_1$ becomes $E^{[R-2]}P$ because the outermost copy of the constant function $z_0$ discards its argument. Exactly $R-2$ operands remain.

### The old answer was zero

Now take $b=E^{[R+2n-8]}P$. Put $h=L^{[n-2]}(D y)=E^{[R-1]}P$. The second and third leaves are $z_1=D(L h)$ and $z_2=L(D h)$. Consequently
$$
Z\,z_0\,z_1\,z_2=z_1\,z_2=z_2(L h)
=h(L h)(K(L h))=E^{[R-3]}P .
$$
Again the number of remaining operands is exact. None of the three proofs needs P to have a weak head. In particular P may be the ordinary head loop $\Omega=(\lambda x.x x)(\lambda x.x x)$.

## Making the parent know the length of the stack

There is a real circularity to resolve. The path to y determines p, hence R, and the eraser count inside y depends on R. The [wire compiler](551-wire.md) supplies a way to send the path itself as data. Here is the full adaptation in [extend587.py](../extend587.py).

Let d be the required progression step. Write $d=2^e d_o$ with $d_o$ odd, and set $s=\max(1,e-n)$. Use a binary word of value m to be specified below. Define p by concatenation
$$
\mathrm{bits}(p)=\mathrm{bits}(m)\ \Vert\ 11100\ \Vert\ 0^s,
\qquad p=(32m+28)2^s .
$$
The path to the common parent has only $s-1$ of those final zeroes. The word 11100 is an [open identity](552-fold.md#an-address-without-a-residue-search). So it suffices to make the path m produce $E^{[2(s-1)]}y$.

The original wire reader accepts four fields and a final target. At the end it calls a fixed routine on the reconstructed m, K and the target. Replace just that routine by **handler**. Its instructions, with all numbers Church encoded, are

~~~text
p     = (32m + 28) · 2^s
B     = 2^n
R     = 2^(pB+n) − (pB+B)
count = R + 2n − (8 if the old answer was zero, otherwise 4)
b     = count K P
y     = λa c.c C_n b
return (2(s−1)) K y
~~~

Addition concatenates iterations, multiplication nests them, powers of two iterate doubling on one and subtraction iterates predecessor. All operands of subtraction give nonnegative differences here. The handler is fixed **before** its own SK spelling is taken. In the wire frame use prefix 1, the reset, the actual reader code, data fields describing the prefix, reader, target and padding, then the actual target. The reset erases all leading path history. The data fields use the same decoder as in 551 and reconstruct the exact binary integer m including the padding. This builds the requisite parent without solving a fixed-point equation for a number.

It remains to put N on the progression. The power of two in d is already taken care of. For the odd part let $c=\mathrm{lcm}(5,d_o)$. We require $32m+28\equiv0\bmod c$. Choose $t\ge3$ with $2^t\equiv1\bmod c$ by cycling powers of two, which are invertible modulo odd c. Reserve $c-1$ width-t blocks in the last data field. The wire encodes A as 0 and K as 100, so each block can be all zeroes or a one followed by $t-1$ zeroes. Changing any one block adds the same invertible residue to p modulo c, since the positions are spaced t bits apart. Changing between zero and $c-1$ blocks attains every residue. This also ensures $m\equiv1\bmod5$, as required by the original wire format. The final index is $N=p2^n+n$. Its selector is in range, with far more than enough leading zeroes for the reset. This proves the theorem for every step d.

## A whole progression of genuine divergence

Compile $\Omega$ by the construction. Hold all the digits of p fixed as a suffix and prepend arbitrary higher bits, for example by replacing p with
$$
p'=p+j\,(5d)\,2^{\mathrm{bitlength}(p)},\quad j\ge0 .
$$
The new input $N'=p'B+n$ remains on the original progression and in the selector residue. The reset still manufactures the same y with the **old** eraser count. The copy and the start of the right block are unchanged. There are at least R operands after the copy, so the old calculation reaches $\Omega$, possibly with more arguments. This precludes even a weak head. In fact this last argument alone, together with the four residue exclusions, suffices to separate U and W on identity progressions.

## Replay and limits

~~~sh
python3 -B first588.py
python3 -B first589.py
python3 -B extend587.py --check
python3 -B -m unittest -v test_extension587 test_wire551 test_fold552
~~~

The [replay](587-replay.txt) includes two binary template checks. Input nine is a small **synthetic test of the boundary**, with the old answer supplied separately. No success at nine is assumed or inferred. The checker verifies the open parent equations, tests the three possible responses with free targets and mock tails, validates the arithmetic primitives, parses the emitted SK frames and replays the reader to the arithmetic boundary. It checks a step of $7\cdot2^{12}$ as well as step one. These are component checks. The universal claims are mathematical proofs, without a Lean certificate.

The compiler writes n low bits even before accounting for its new code. Applying it literally to the enormous known addresses of U is impractical. The theorem gives a structural distinction between the two 90-bit sources. It neither decides all inputs in the remaining residue nor bounds the smallest universal source beyond the [existing census](574-choices.md).
