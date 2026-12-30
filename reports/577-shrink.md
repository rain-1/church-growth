# 577. A short dictionary that can build any tree over the wrong generator

[Checker and census](../shrink577.py) · [90-bit root enumerator](552-fold.md) · [Four syntax tests](557-fold.md) · [75-bit vertex construction](573-vertex.md)

A tempting shortcut to a smaller root enumerator is to use a single closed generator. At **84 bits** we can reset an arbitrary state to I or K and push *any application tree* over a particular generator Y. But every such tree that has a normal form starts with at least three lambdas. Even the identity is out of reach as a tree. The same argument rules out the first-leaf selector of [552](552-fold.md) for either ordering of the two branches.

The useful result is a test for this obstruction that only looks at the generator. It can reject a proposed compiler without bounding the size of the programs it emits.

## The 84-bit dictionary

Use ordinary full normal-order β reduction, without η. Write applications left-associatively. Y here denotes the displayed generator, unrelated to a fixed-point combinator.

~~~text
I x       = x
K x y     = x
Y f g z   = f (g (K z) z)
D x       = λa.a x
F g t x   = g (g t (D x)) (x Y)
U n       = n F I n n

000101010110000000010111100101111011000011011001100000000111100101110001101000101010
~~~

Expand K z as λd.z and inline D x. The shell costs 45 bits, D x costs 9, and x Y costs 30. A word acts on a free x from left to right. Digit 0 wraps the current value in D. Digit 1 applies it to Y. This is the leaf calculation inside U, before any selection.

| Word | Result |
|---|---|
| `1` | x Y |
| `01011` | λu v.x (u v) |
| `0011` | I |
| `0010111011` | K |

The trick is that $Y(K u)u\,v=_\beta u$ for **every** v. Thus

$$
Y(Y x)Y\,u\,v =_\beta
x\big((Y(K u)u)(K v)v\big) =_\beta x(u v).
$$

This proves the second row by reducing under the two binders. The third follows from $Y(D x)Y\,u=_\beta (D x)(Y(K u)u)=_\beta u$. For the fourth, read `0`, then `01011`, then `1`. The state is now $J=\lambda b.Y\,b\,x$. The final `011` gives $Y\,J\,Y$. Under two binders,

$$
Y\,J\,Y\,u\,v
=_\beta J(Y(K u)u)v
=_\beta Y(Y(K u)u)x\,v
=_\beta u .
$$

Write a tree in prefix order, using `1` for each leaf and `01011` for each application. Induction gives $x\,T$ for the represented tree T. Prepend the I reset to obtain T, even from an arbitrary unknown initial state. The K reset does **not** give a push of K. It throws away x.

## Two trailing arguments stay out of reach

Consider the class G of terms built from Y by application and by wrapping a term t as $K t=\lambda d.t$ with d fresh. Start a call-by-name head machine with a member of G and at most two arbitrary arguments. The invariant is that the current head belongs to G, and all arguments except possibly the last two also belong to G.

* Unwinding an application adds a member of G at the front of the stack.
* A K wrapper discards an argument and continues with another member of G.
* With three arguments, Y replaces $f,g,z$ by the new head f and the one argument $g(K z)z$. The first consumed item f must belong to G. If the new argument is before the last two positions then both g and z were before them too, so it belongs to G. Otherwise its contents are unrestricted.

An underapplied constructor returns an abstraction. These are all the rules. Hence no such run can reach a fresh external variable as its head. If a closed member of G had a normal form with at most two leading binders, applying it to that many distinct fresh variables would expose one at the head. This contradicts the invariant. The proof permits divergence and says nothing about a particular tree terminating.

This also gives a selector obstruction **before** the payload. On $C_n=\lambda f x.f^{[n]}x$, $n\ge2$, taking the append branch n times gives

$$
C_n\,Y\,Y\,\underbrace{Y\cdots Y}_{n-2}
=_\beta (Y^{[n]}Y)\,\underbrace{Y\cdots Y}_{n-2}.
$$

That is a Y-tree, so it cannot be K. With D first instead, the left edge ends at $D t$ for some t. On fresh p and q it gives $p\,t\,q$, while K gives p. Thus changing the assignment of zero and one cannot recover the literal K at leaf zero used by the 90-bit selector.

## An automatic rule for any number of trailing arguments

Fix r. Use a bit mask on the free de Bruijn indices of a β-normal term. Marked indices can receive arbitrary terms. The other indices can receive only terms already certified by this rule. Test a variable by requiring it to be unmarked. Test an application by testing both children with the same mask.

For a maximal abstraction block $\lambda x_1\ldots x_m.h\,A_1\cdots A_p$, the head h is a variable by normality. For **each** $0\le j\le\min(m,r)$, perform the following check.

1. Extend the environment by m variables, marking only the final j of the new ones.
2. Require h to be unmarked.
3. Recursively check the first $\max(0,p-j)$ operands with this extended mask.

The invariant now allows an arbitrary suffix of at most r arguments. Call a closure certified if its code passes the test and its environment has certified entries for the unmarked variables. Marked entries may contain fresh external variables. When the machine consumes an abstraction block, j of its arguments may have come from the arbitrary suffix. The remaining suffix has length at most $r-j$. The rule allows at most j unchecked operands before that suffix. Every other operand and the new head have certificates. Variable lookup and application unwinding preserve the same invariant. With insufficient arguments the block still returns an abstraction. This proves the claimed exclusion for every finite head computation. Checking each constructor suffices for arbitrary trees over multiple certified generators as well.

For a second example set $Z f g z=f(K g)(g z)$ and $D' x=\lambda a.a(K x)$. In the 88-bit shell, `01` already implements application since $Z(K x)u v=_\beta x(u v)$. The case $j=1$ matters here. The first operand $K g$ has to pass the test even when the last input z is arbitrary. It does. The same two-position exclusion follows for all Z-trees.

## Census and scope

The [checker](../shrink577.py) enumerates closed normal generators of up to 31 bits that pass the four tests of [557](557-fold.md). This is the size range for the 9-bit D action and the 4-bit cost of appending the generator inside a shell shorter than 90 bits. The four tests require erasure, duplication, a two-variable operand and a three-variable scope. These require at least four binders, four leaves costing at least 11 bits and three applications, hence 25 bits. The columns count sufficient certificates, with the last column a subset of the preceding one.

| Generator bits | Pass four tests | Exclude I by r=1 | Exclude K by r=2 |
|---:|---:|---:|---:|
| 25 | 62 | 12 | 6 |
| 26 | 218 | 62 | 23 |
| 27 | 356 | 137 | 60 |
| 28 | 410 | 156 | 70 |
| 29 | 1,272 | 380 | 195 |
| 30 | 2,946 | 683 | 313 |
| 31 | 6,332 | 1,353 | 594 |
| **Total** | **11,596** | **2,783** | **1,261** |

**The 84-bit example is unique in a small search.** For the 280 generators in the first two rows, keep the same wrapper D and try every binary word of length zero through five. Among all 17,640 pairs of a generator and a word, just one gives $\lambda u v.x(u v)$ on a free x. It is the Y above with `01011`. The checker compares each expression with that normal target by weak-head reduction, recursively inspecting matching constructors. A mismatch between an abstraction and a neutral term, or two distinct neutral spines, cannot disappear under further reduction. All comparisons finish without a fuel limit. Reversing the branch assignment simply complements the words.

The test leaves room for a different selector, more elaborate words, or a compiler exploiting extra arguments supplied by the surrounding fold. In particular, ruling out bare Y-trees as a basis does not rule out a representation decoded by applying such a tree to a longer stack. Neither example establishes root universality below 90 bits.

~~~sh
python3 -B shrink577.py
~~~

This checks the two expanded sources, the open word identities, the short-word search and the syntax census. The unbounded stack argument is a mathematical proof.
