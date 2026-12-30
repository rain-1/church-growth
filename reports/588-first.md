# 588. Two fifths of the 90-bit enumerator hit the same family of loops

[Replay](../first588.py) · [The 90-bit source](552-fold.md) · [Flow checker](562-front.md)

The [universal enumerator](552-fold.md) already diverges at weak head on two entire residue classes, apart from the first input in each. We give finite proofs that ignore every leaf past position 87, starting at position zero. A subtlety is that a prefix can lack a full normal form, then recover one, then lose even its weak head on the very next leaf.

~~~text
I x       = x              Z x y   = y
K x y     = x              S x y z = x z (y z)
M x y     = x y x          D x a   = a x
L x       = x S K
G g t x   = g (g t (L x)) (D x)
U n       = n G I n n
~~~

Expand these definitions literally. Input $N=C_n=\lambda f x.f^{[n]}x$ is supplied for free. We use call by name for weak heads and full normal order for normalization. All equations use β alone.

| Input | Result |
|---|---|
| 2 | $C_4$ |
| 3 | $\lambda a.a\,v\,v\,v$ where $v=D(D C_3)$, with v normalized |
| $n\equiv2,3\bmod 5$, $n\ge7$ | No weak head |

In particular neither class can return the identity I.

## Two finite pieces of an infinite family

The [fold calculation](552-fold.md#the-fold-still-chooses-a-program) gives $U N=N x_0 x_1\cdots x_{2^n-1}$, where $x_i$ follows the n digits of i from N, taking L at zero and D at one. For $n\ge7$ the first two L steps give I and L cycles through $I,Z,K,S,M,I$. Thus for residue r modulo five the first $2^d$ leaves are the d-step descendants of entry $r-d\bmod 5$ of the zero-based list $[S,M,I,Z,K]$, provided $n\ge d+2$. We need d equal to 6 and 7 respectively.

For residue two $N x_0=N I=I$. For residue three $N x_0 x_1=N Z x_1=I$. In each case start with I and append leaves from index $r-1$. The following little table gives the only long finite reductions needed. Put

~~~text
A_m x   = x (K x) x followed by m further copies of (K x)
F b c d = b (K b) d (c d)
Y x     = x A₀ (K x)
R a c d e = a c e (d e)
T a b   = a (K (R a)) u (b u)       where u = a (R a) b
~~~

| Residue | Prefix including this index | Prefix reduces to | Following leaves |
|---|---:|---|---|
| 2 | 42 | $\lambda a.a\,F\,(A_2\,a)$ | $D(D A_1), K, D Y$ |
| 3 | 84 | $T$ up to β | $D A_2$, then any two terms |

For a reproducible derivation, let $d_i$ be the bit length of i. Start at the listed cycle entry for $r-d_i$, walk the ordinary binary digits of i, apply the current prefix to this result, and β-normalize. Stop at the stated cut. The [checker](../first588.py) compares both normal forms with those of the displayed formulas.

**The common loop.** Every $A_m A_m$ diverges at weak head. With $A=A_m$, the first contraction exposes $A(K A)$ followed by operands. Contracting this prefix gives $(K A)(K(K A))(K A)$ followed by m copies of $K(K A)$. The K contraction restores $A(K A)$ in front of that suffix. No argument from outside the prefix is ever inspected.

## The disappearing divergence at 43

Set $w=D(D A_1)$. Applying the prefix at 42 to w gives

$$
w\,F\,(A_2 w)=_\beta \lambda d.d\,A_1\,((A_2 w)\,d).
$$

This has a weak head. The body cannot fully normalize. Indeed $A_2 w$ demands $w w$ since $w(K w)=w$, and $w w$ demands $A_1 A_1$. Under the binder d the argument is permanent.

Leaf 44 is K. It erases the entire divergent argument and returns the normal form $A_1$. Leaf 45 is $z=D Y$. Now

$$
A_1 z=z(K z)\,z\,(K z)=z\,z\,(K z)=Y\,Y\,(K z).
$$

But $Y Y=Y A_0(K Y)$ demands $A_0 A_0$. This time no suffix can help.

## The disappearing arguments at 87

For arbitrary v,b,c let $a=D v$, $u=a(R a)b$. A direct open reduction gives

$$
T\,a\,b\,c
=R\,a\,u\,(b u)\,c
=u\,v\,c\,(b u c)
=v\,v\,v\,(b v)\,c\,(b u c).
$$

At leaf 85 take $v=A_2$. The next two leaves need no analysis. Their presence forces the self-application and the same loop.

## Four boundary inputs

Two and three are small enough to normalize the actual list of leaves directly. Seven and eight fall one leading zero short of the cycle argument. For each of these, normalize the actual prefix through the specified cut, append one leaf and simplify just to weak head, then append one more. The [depth-four flow check](562-front.md) excludes a weak head for the resulting term. It saturates without any possible root return.

| n | Last normalized index | Last appended index | Queue events |
|---|---:|---:|---:|
| 7 | 36 | 38 | 906 |
| 8 | 62 | 64 | 1,224 |

Run **python3 -B first588.py** for the source, reductions and flow checks. The infinite suffix argument uses the fact that a closed operator without a weak head cannot acquire one from further arguments. The proof makes no classification of the other three residue classes.
