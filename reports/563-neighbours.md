# 563. A universal alphabet inside a fold that always ends at S

[Compiler and checks](../neighbours563.py) · [The direct-push obstruction](559-budget.md) · [A basis built from two inputs](560-supply.md) · [The 90-bit enumerator](552-fold.md)

A 79-bit program produces a row of arguments containing enough information to build every closed lambda term. Its actual answer is **S at every input from four**. Which fact you see depends on whether you inspect the arguments before they have been applied.

We can group consecutive leaves in three useful ways.

* **Sixteen leaves** make either K or S, using two different fixed application trees on the same leaves.
* **Forty-eight leaves** read a bit using one fixed tree. Sliding the window changes the answer. Repeated windows can read an entire Jot program.
* A **single fixed prefix tree** can turn the whole row into any prescribed function of the input, for all sufficiently large inputs. In particular a prefix of 4,065 leaves suffices to replay the 90-bit enumerator from input twelve.

Changing parentheses changes the program. These results isolate the cost of assembly. The 79-bit source pays for generating the arguments in their original order. The extra application tree has to be supplied separately. We have no sub-80-bit single-input enumerator here.

## The source

~~~text
I x       = x
K x y     = x
S x y z   = x z (y z)
F g t x   = g (g t (x K)) S
U n       = n F I n n

0001010101100000000101111001011110110011000001100000000101111010011101000101010
~~~

Expand the definitions literally. The input is $C_n=\lambda f x.f^{[n]}x$, free of charge. We use untyped β conversion, no η, and full normal order when asking for a normal form. Put $Z=C_0$, $A=K\,K$ and $V=S\,A$. We have

$$
U\,C_n =_\beta C_n\,x_0\,x_1\cdots x_{2^n-1}.
$$

Indeed $F^{[d]}I$ applied to t and x appends the depth-d descendants of x to t, left subtree first. The base case gives $I\,t\,x=t\,x$ and the step appends first the descendants of $x\,K$, then those of S. Consequently the word for $x_i$ is the n-digit expansion of i with leading zeroes. A zero appends K. A one discards the entire current value and resets to S.

At i positive only the number of trailing zeroes $v_2(i)$ matters. Starting at S and appending successive copies of K gives

| Trailing zeroes | 0 | 1 | 2 | 3 | 4 | 5 | 6 | … |
|---|---|---|---|---|---|---|---|---|
| Value | S | Z | I | K | A | K | A | … |

These are immediate β identities, including $S\,K=Z$ and $A\,K=K$. For $n\ge2$ the exceptional leaf $x_0$ is $K\,(K\,K)=K\,A$. Its first two appended arguments produce $C_n\,K\,K=K^{[n]}K$, and the remaining $n-2$ arguments consume the same number of erasers. Thus the positive part of the row has the form

~~~text
S Z S I S Z S K   S Z S I S Z S ?   S Z S I S Z S K   …
~~~

Each question mark is K or A. The final row ends just before a question mark.

## Why the original program fails

For $n\ge4$ the first nine leaves leave I in control. First $C_n\,x_0\,x_1=A$ since $x_0$ is a constant function with value A. Then

$$
A\,Z\,S\,I\,S\,Z\,S\,K
=_\beta S\,S\,Z\,S\,K
=_\beta S\,K\,K
=_\beta I.
$$

Put $H=(S,Z,S,I,S,Z,S)$, writing $q[H]$ for q applied successively to those seven arguments. Each of the following five states synchronizes to S.

| q | Some intermediate expression in $q[H]$ | Result |
|---|---|---|
| I | $S\,I\,S\,Z\,S=Z\,(S\,Z)\,S$ | S |
| K | $S\,S\,I\,S\,Z\,S=S\,Z\,(S\,Z)\,S$ | S |
| A | $K\,Z\,S\,I\,S\,Z\,S=Z\,I\,S\,Z\,S$ | S |
| Z | $Z\,S\,I\,S\,Z\,S$ | S |
| V | $K\,(S\,Z)\,S\,I\,S\,Z\,S$ | S |

For example $S\,Z\,S$ reduces to $\lambda y.S\,y$, which reduces under the binder to the literal normal form S. A complete block adds K or A after H, leaving Z or V. The final incomplete block is exactly H. This proves that U returns S for all $n\ge4$. For inputs zero through three the respective answers are I, $K\,S$, $K\,S$ and $S\,S\,I$, by direct substitution.

Even allowing the selector to enter at **any positive index** and stop at any later leaf gives only finitely many β classes when association stays leftward. Every nonempty suffix of a complete eight-leaf block starting at the corresponding offset reduces as follows.

| Offset within the block, one-based | Final letter K | Final letter A |
|---|---|---|
| 1, 2, 3, 4, 5 or 7 | Z | V |
| 6 or 8 | K | A |

Each entry follows by applying the indicated suffix of H to the final letter with left association. The checker verifies all sixteen entries. Subsequent complete blocks synchronize by the previous table. Only two partial blocks of bounded size can remain. Thus moving the selector around a left-associated stack cannot extract a universal answer from these leaves.

## A complete alphabet in sixteen consecutive positions

Start a block at $16j+1$, with $j\ge0$. Use every leaf exactly once in the given order. Parenthesize the first eight as

$$
B=S\,\big(Z\,(S\,(I\,S))\big)\,(Z\,S)\,K.
$$

Both Z applications return I, so $B=S\,I\,I\,K=K\,K=A$. Write $[r..s]$ for any single tree on positions r through s within the block, in order. The rest can now choose either operation.

| Desired answer | Tree on all sixteen leaves | Calculation |
|---|---|---|
| K | $B\,[9..16]$ | $A\,q=K$ |
| S | $B\,(S\,Z)\,S\,[12..16]$ | $A\,(S\,Z)\,S\,q=K\,S\,q=S$ |

The possibly variable sixteenth letter is always inside an erased group. For a prefix SK program with h terminal letters, replace every terminal by its consecutive sixteen-leaf tree and use the application's original parentheses between these trees. This consumes exactly $16h$ consecutive leaves. Bracket abstraction without η supplies such a program for every closed term P, including divergers.

One can also use **the entire original list**, keeping the leading numeral and preserving order throughout. Make the following tree, now using absolute indices with $x_0$ at zero.

~~~text
Cₙ x₀ x₁ [2..16] [17..16(h+1)] [16(h+1)+1..2ⁿ−1]
~~~

The middle group of $16h$ leaves produces P. The leading three terms yield A, which erases the first group and puts K in charge. The last group is erased by K, leaving P. There is room for every group as soon as $2^n\ge16(h+2)$. This construction uses the target in the choice of parentheses.

## A single tree that reads an address bit

We can also hold the local parentheses fixed. Let the starting position be $16j$ with $j>0$. Use offsets 0 through 47. At offset zero the letter X is A if $v_2(j)$ is even and K otherwise. At offset 32 the letter Y obeys the same rule for $j+2$.

Offsets 1–8 and 33–40 both make B as before. Offsets 9–31 make a bridge that returns I despite the unknown middle of the block. The bracketed interval is a single argument.

$$
D=S\,(Z\,[11..25])\,Z\,(S\,(I\,S))\,Z\,S.
$$

Indeed $S\,I\,Z\,q=q\,I$. Substituting $q=S\,(I\,S)$ leaves $S\,S\,I\,Z\,S=S\,Z\,Z\,S=I$. Now use the fixed tree

$$
X\,B\,\big((D\,Y)\,B\,S\,[42..42]\big)\,[43..47].
$$

The literal S in the inner tree is the leaf at 41. For any p and q, $K\,A\,p\,q=K$ whereas $A\,A\,p\,q=p$. The two observations therefore give S exactly when both X and Y are A. This holds for odd j. For even j, precisely one of j and $j+2$ has valuation one, so at least one observation is K. This proves the claimed bit test.

For instance set $j=2+\lfloor n/2^i\rfloor$. The window reads the ith binary digit of n, with S for one and K for zero, using exactly the same tree for every digit. It fits for every $n\ge8$, since $16(n+2)+48\le2^n$ on this range. The arithmetic locating the window remains external. An internal selector would have to pay for it.

## A universal schedule made of local bit reads

Here is a way to use the bit test repeatedly. This version has no universal interpreter buried in a header. An external rule places identical instruction trees at arithmetic offsets. For **every** $n\ge84$ the resulting tree evaluates the [Jot](492-universal.md#one-input-does-three-jobs) word obtained by dropping the leading one in the binary expansion of n.

The Jot state starts at I. Reading a zero replaces x by $x\,S\,K$. Reading a one replaces it by $H\,x$ with $H\,x\,a\,b=x\,(a\,b)$. These operations can be selected by the K or S returned by our window. Define

$$
T\,p\,x = p\,(K\,K)\,(K\,(K\,(H\,x)))\,I\,(x\,S\,K)\,I.
$$

With $p=K$ the first three arguments produce K. With $p=S$ they produce $K\,(K\,(H\,x))$. Thus the last two arguments implement exactly the two Jot transitions. Translating T by bracket abstraction gives 84 SK leaves. Shorten the final erased group in its block encoding by one leaf. This still leaves a nonempty group and gives T a width of $16\cdot84-1$.

Write $m=\lfloor\log_2 n\rfloor$. For $0\le i\le m$ set

$$
j_i=4in+2+\lfloor n/2^i\rfloor,\qquad d_i=16j_i .
$$

At $d_i$ for $i<m$ put the parity window $p_i$. Immediately before each window put T. Its first position is $d_i-16\cdot84+1$, aligned at 1 modulo 16. At $d_m+1$ put I using three blocks for $S\,K\,K$. Extend each window's last erased group to fill all leaves until the next instruction or I. The instructions are combined as

$$
T\,p_0\,(T\,p_1\,(\cdots(T\,p_{m-1}\,I)\cdots)).
$$

This is one interval. The first instruction starts at index at least 33. Successive $d_i$ differ by at least $48n$, more than enough for the intervening window and T. The last I ends at $d_m+48=64mn+96<2^n-1$, since $m\le n$ and the quadratic bound fits from 84 by induction. Use the same surrounding tree as in the direct construction, namely $C_n\,x_0\,x_1$ applied to the unused prefix starting at $x_2$, the whole instruction interval, then the remaining tail. Those two unused groups are erased.

The parity of $j_i$ is exactly bit i of n. The innermost step reads bit $m-1$ first. This proves the claimed Jot interpretation without asking the scheduler to branch on a symbol or parse an SK expression. Universality follows by encoding a prefix SK program with application, K and S represented by `1`, `11100` and `11111000` respectively. These words act on a state x as $H\,x$, $x\,K$ and $x\,S$ by direct β calculation. Induction on the tree proves that its word sends x to x applied to the represented term. Prefixing the SK target by applications of the identity $S\,K\,K$ allows arbitrarily long equivalent programs.

This second type of schedule depends on the input through its spacing, unlike the fixed prefix below. It isolates a smaller implementation goal. Can a short lambda fold generate those distant gaps and put the steps in the correct association?

## One fixed prefix suffices for a whole function

Fix any closed P. We can choose one finite pattern of parentheses that yields $P\,C_n$ for every sufficiently large n. Only the length of one erased tail varies. This gives a clean description of how much work a hidden parser could be doing.

Let $\mathrm{succ}\,v\,f\,x=f\,(v\,f\,x)$ and define

~~~text
T p c = p (λv.c (succ v))
X c   = c C₀
R u q = P u
~~~

Induction on n gives $T^{[n]}X\,c=_\beta c\,C_n$. Compile T, X and R separately into blocks. Use the complete list in this association.

~~~text
Cₙ (x₀ x₁ [2..16] T [one filler block]) X R [the entire remaining tail]
~~~

Since $x_0=K\,A$, the parenthesized argument reduces to T. The result is $R\,C_n$ applied to the tail, hence $P\,C_n$. Each of T, X and R denotes its fixed group of blocks, all aligned at positions 1 modulo 16. The filler occupies exactly sixteen leaves. If the three SK programs together have h terminal letters, the pattern consumes $33+16h$ leaves before the final nonempty tail.

For the literal [90-bit enumerator](552-fold.md) the supplied translation has $h=252$. Its fixed prefix occupies 4,065 leaves, so all $n\ge12$ work. The original enumeration compiler already supplies arbitrarily large addresses for each target. This illustrates both the power and the cost of reassociation. The extra tree encodes a full program. Compressing that control into a small closed fold is still open.

## Replay

~~~sh
python3 -B neighbours563.py
~~~

The [script](../neighbours563.py) checks the source, small complete unfolds, all entry offsets, both boundary letters, the bridge with a free unknown interval and all 253 available parity windows at input twelve. It constructs actual order-preserving application trees for small targets and tests the fixed prefix on four functions at two inputs each. It also checks six Jot schedules from input 84 with the long erased groups replaced by distinct free atoms. The 90-bit example checks its prefix size and uses the general induction. No astronomical address is expanded.

For the Jot schedule use `jot_plan(n)` and `instantiate(jot_plan(n), n, opaque=True)` to leave the long erased intervals symbolic. For a new target, use `direct(sk.from_blc(bits))` or `uniform(sk.from_blc(bits))`. The plan is finite. Its first admissible input is `width(plan).bit_length()`. The routine `instantiate(plan, n)` materializes all $2^n$ leaves, so reserve it for small examples. The proofs above are mathematical and computational, without Lean verification.
