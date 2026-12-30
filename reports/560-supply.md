# 560. A 76-bit program that produces its own combinatory basis

[Source and compiler](../supply560.py) · [Executable checks](556-replay.txt) · [Why the input matters](557-fold.md) · [What a single address would require](559-budget.md)

Here is a program with only three distinct answers. Two of them, combined by application alone, can express **every closed lambda term**. The order of the arguments matters. Swap two variables, give the resulting main instruction the same eraser for free, and even S becomes impossible.

~~~text
D = λu v w.w
Z = λu v.v
G = λn a b c.n (λp k.k p c (p D)) (λu.b) (λp.a (p Z))

0000000001010111110000001010110110111001110000000100011100001111100110000010
~~~

Expand D and Z literally. Use untyped lambda calculus and β reduction without η. Write $C_n=\lambda f x.f^{[n]}x$. Full normal order reaches the following normal forms.

| Input | Output of G |
|---|---|
| $C_0$ | $E=\lambda a b c.b=K\,K$ up to β |
| $C_1$ | $\lambda a b c.a\,b\,c\,b$ |
| Every $C_n$ for $n\ge2$ | $J=\lambda a b c.a\,(c\,b)\,c\,b$ |

**Theorem.** For any closed term M we can effectively construct an application tree whose only leaves are $G\,C_0$ and $G\,C_2$ and which is β-convertible to M. The claim includes nonnormalizing M. No auxiliary combinators are needed as leaves.

**The distinction that matters for Church Growth.** The compiler supplies the tree. An enumerator would have to assemble it inside the program, starting from just one numeral. G itself has only three normal forms, so it is a particularly clear example of the difference. Our [90-bit enumerator](552-fold.md) handles the assembly too.

## Why this really uses the numeral

Look inside G. In every application $M\,N$, the operand N, considered by itself, has at most one free variable. For instance the three operands of n capture respectively c, b and a. The [operand lemma](557-fold.md#the-operand-lemma) says that this restriction survives every β step. It also survives application of closed terms satisfying it. This rules out even a hidden implementation of J or S in the source alone. Their operands $c\,b$ and $g\,x$ require two variables.

The large numeral breaks this restriction. In fact $C_2$ is the first numeral that can. The following calculation shows how a single occurrence of the input turns that opportunity into a reusable instruction.

Put $P_0=\lambda u.b$ and $P_{i+1}=\lambda k.k\,P_i\,c\,(P_i D)$. The body is $P_n\,H$ with $H=\lambda p.a\,(p Z)$. Now

$$
P_i D=_\beta b\quad(i\ge0),\qquad
P_{i+1} Z=_\beta c\,(P_i D)=_\beta c\,b .
$$

The first equation follows by induction because D takes the third field. The second follows because Z drops the first field and applies the second to the third. Consequently

$$
P_{i+1} H=_\beta a\,(P_i Z)\,c\,b.
$$

At zero the seed ignores H. At one $P_0 Z=b$. At every later input the two trailing arguments are still there, ready for the caller. Keeping them is what brought the cost below 80 bits.

## Recovering the basis

The search used normal forms to merge equivalent small application trees. It found the reverse application D′, duplication W and argument exchange C. The following factorization explains why composition is available too. Each right side below abbreviates a tree. The letters t in the definitions of H, R and L are **metavariables for trees**, so these instructions require no bracket abstraction.

~~~text
K     = E E
Z     = J (K K)
D′    = J Z
W     = J (K (J K))
H(t)  = J (K (K t))
R(t)  = J H(H(t))
C     = J (K R(J)) K
L(t)  = C R(t)
B     = C (L(C) L(D′))
S     = B (B W) (B B C)
~~~

Indeed E E contracts to K. For the other rows use $J\,t\,x\,y=t\,(y\,x)\,y\,x$.

* $Z\,x\,y=y$ and $D'\,x\,y=y\,x$. Also $J\,K\,x\,y=y\,x\,x$, so $W\,x\,y=x\,y\,y$.
* $H(t)\,x\,y=t\,x$. Applying that twice gives $R(t)\,x\,y=H(H(t))\,(y\,x)\,y\,x=t\,(y\,x)$.
* $C\,x=R(J)\,x\,K=J\,(K\,x)$, so $C\,x\,y\,z=x\,z\,y$.
* Thus $L(t)\,x\,y=t\,(x\,y)$. In particular $L(D')\,x\,y\,z=z\,(x\,y)$. This is composition with its arguments rotated. We have
  $B\,f\,g\,x=L(C)\,L(D')\,g\,f\,x=C\,(L(D')\,g)\,f\,x=f\,(g\,x)$.
* Finally $S\,f\,g\,x=W\,(B\,(C\,f)\,g)\,x=f\,x\,(g\,x)$.

These are β identities. The [checker](../supply560.py) normalizes the entire expanded trees, starting with the original 76 bits at each leaf. K takes two leaves and this expression for S takes 407. We have made no attempt to minimize that second cost.

Translate a closed target by ordinary bracket abstraction, using $[x]x=S\,K\,K$, $[x]t=K\,t$ when x is absent, and $[x](u\,v)=S\,([x]u)\,([x]v)$ otherwise. Each rule implements substitution by forward β steps on receiving an argument. For a closed abstraction itself the same rules give the desired β-conversion under its binder. Replace each K and S with the trees above. This proves the theorem without evaluating the target.

## The other order cannot work with K

Exchange b and c in the body of G. From two onwards this gives $J_0\,a\,b\,c=a\,(b\,c)\,b\,c$. We show that **no application tree over $J_0,K$ gives S**. We allow K directly for this comparison. The claim concerns these two generators only.

Suppose such a tree T exists. Give it three fresh atoms f, g, z. Use a stack written head first, decomposing a head application into its two entries and contracting saturated K and $J_0$ by

~~~text
K   A B   ...   → A ...
J₀  A B C ...   → A (B C) B C ...
~~~

Every combinator is treated as an atom until saturated. Partial application would stop at an abstraction, which cannot happen on the way to a head f. Measure depth from the bottom of the list, with the last entry at zero. Give z rank zero and z-free terms rank $-\infty$. A compound containing z has rank

$$
r(P Q)=\max(2,r(P)+1,r(Q)+2).
$$

At depth d the rank is at most d, except that the head may have rank $d+1$. This holds initially on $T,f,g,z$. Splitting an application preserves both bounds by the two offsets in the formula. K moves A to the head one level lower, using its one unit of slack. In the $J_0$ rule, if C has depth d then B has depth $d+1$, so $B\,C$ fits at depth $d+2$. A becomes the head at its old depth.

Further, **whenever z survives the last entry is literally z**. The only possible changes of the last entry are splitting a sole compound, which cannot contain z by the head bound, and contracting K A z on an otherwise empty stack. A had depth one as a nonhead, so it is z-free or literally z. Once lost, z cannot reappear.

To normalize to $f\,z\,(g\,z)$ the machine would have to reach f with exactly two arguments, the second convertible to $g\,z$. That argument is either z-free or literally z. Neither can work. This proves the separation.

## An 88-bit version that produces S directly

The earlier, longer construction is useful for a different question. Let

~~~text
M = λn a b c.n (λp k.k p b (p D)) (λu.c) (λp v w.a w (p Z))
~~~

In the same calculation with b and c exchanged, the last continuation consumes all three fields. At every input from two it gives $a\,c\,(b\,c)$, exactly S. At one it gives $a\,c\,c$. The checker tries all six orders for the predecessor, b and the recovered c. It finds the shortest closed, β-normal, affine selectors satisfying the operand restriction through 16 bits, with ties broken by enumeration order. The resulting source lengths are 88, 97, 88, 97, 99 and 99. These figures concern this template alone.

**Consequence.** For every closed P there is a source satisfying the operand restriction, with a single occurrence of the supplied numeral, whose answer is β-convertible to P for every $n\ge2$. Write its SK translation using a variable s in place of S and literal K. Call that tree $T_s$. Use $\lambda n.(\lambda s.T_s)(M\,n)$. Every operand in the tree has at most s free and the argument $M\,n$ has only n free.

There is even a fixed enumerator in this restricted source language. Translate the [90-bit step](552-fold.md) into a combinatory expression with S left as an open slot s. Normalize this open expression to obtain $F_s$. Use

~~~text
λn.(λs.n F_s I n n) (M n)
~~~

The checker verifies the operand restriction on all **403 bits** and restores S in the step, obtaining exactly the old step by β reduction. The original addresses are at least nine. Thus every address used in the original proof still works. A generic translation of the entire old enumerator followed by application to n costs 1,032 bits. Both numbers include the input handling, and neither improves on 90.

## Replay

Run `python3 -B supply560.py` with Python 3.10 or later. To compile prefix SK, use `from supply560 import compile_basis` and call `compile_basis("AASKK")` for the identity. The result uses A for application and 0, 2 for the two inputs. The finite checks include the literal normal forms, both permutations through input twelve, the full basis derivation and the restricted enumerator's step. The all-input proofs are mathematical arguments, without a Lean certificate.
