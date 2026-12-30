# 581. A recursive selector whose exact cost counts the ones in the input

[Compiler, step checker and optimality census](../binary581.py) · [The 75-bit tree](573-vertex.md) · [The older stream](492-universal.md) · [Open instructions](552-fold.md)

Here is a working way to preserve the second choice after a jump. Store the number of moves still to be made in the **argument stack**. Each level either absorbs those moves in its left half or hands the unspent moves to its right half. No separate program for subtracting or halving a Church numeral is needed.

~~~text
K x y   = x             Z x y   = y
S x y z = x z (y z)
F g t x = g (g t (λa.a x)) (x S K)
P t x c = c x t
O s     = s Z
U n     = n O (n F P n n) n

0001010110000110000010010101011000000001011110010111101100001101100101100000000101111010011101000001100000000101101101110101010
~~~

Expand the abbreviations literally. This costs **127 bits**. Use ordinary untyped β conversion, without η, with the free input $N=C_n=\lambda f x.f^{[n]}x$. For the step counts use leftmost outermost reduction and count each β contraction once, including the initial application to N. Do not charge for the size of the substitution or equate these counts to wall time.

**Results.**

1. Given any closed term Q, we can compute a suffix w such that **every** integer n whose binary spelling ends in w gives $U C_n=_\beta Q$. No term needs to quote its own source or erase an exponentially long suffix of other programs.
2. On input n the selector reaches its chosen payload in exactly
   $$
   8+12n-3\,\mathrm{popcount}(n)
   $$
   β steps. The tree has $2^n$ leaves. Selection never enters the program at a skipped leaf, even in a calculus without sharing.
3. For this precise method of traversing the tree, **127 bits is optimal**. There is only one possible set of three fields of the allowed cost in the local interface below. This bound allows redexes, self-application and access to N inside all three fields. It is specific to the interface. The [90-bit enumerator](552-fold.md) uses a different one.

## Where the second choice comes from

Let $L x=x S K$ and $D x=\lambda a.a x$. Reading 0 as L and 1 as D from left to right defines $V_w(x)$. Put
$$
B_h(t,x)=F^{[h]}P\,t\,x.
$$
Write out the first step.
$$
B_0(t,x)=P\,t\,x,\qquad
B_{h+1}(t,x)=B_h(B_h(t,D x),L x).
$$
A cell gives $P\,t\,x\,c=c\,x\,t$. Thus $O(P\,t\,x)=t$ regardless of x. The inner right call in $B_{h+1}$ serves as the tail of the entire left half.

Here is the exact routing rule for $m$ pending moves on a tree of height $h+1$.

| Pending moves | Next tree | Moves remaining |
|---|---|---:|
| $0\le m<2^h$ | $B_h(B_h(t,D x),L x)$ with the right half still suspended | $m$ |
| $2^h\le m<2^{h+1}$ | $B_h(t,D x)$ | $m-2^h$ |
| $m\ge 2^{h+1}$ | Tail t | $m-2^{h+1}$ |

For the first row the active tree has height h and seed $L x$. The second and third follow from the identity
$$
O^{[2^h]}(B_h(t,x))=_\beta t.
$$
This identity holds for h zero by the cell law, then at $h+1$ by consuming the left half and applying the same identity to the right half. At each level in the first two rows the next choice is made with precisely the remaining lower digits of m. In particular every length-h path is possible for an independent move count. No comparison or subtraction in the table has to be performed by an external observer.

At the root both h and m are n. Since $n<2^n$, write $w_n$ for n in exactly n bits, including leading zeroes, with $w_0$ empty. The result of the n moves is the cell at that path. The final N is its consumer. For some unforced tail $t_n$,
$$
U N\ \longrightarrow^*\ N\,V_{w_n}(N)\,t_n.
$$
The only operations used to route are the original input iterators and ordinary β contraction. The nontrivial decisions come late in the path because of the leading zeroes. Varying n realizes arbitrarily long prescribed strings of final choices.

## A suffix fixes a program forever

The path word **1110100000** takes an arbitrary open operand to K. In fact the prefix 1110 gives $\lambda a.a(D x)(K a)$. The next 10 gives a further $K a$ in this argument list. Appending a zero supplies S and K, leaving $S S K=\lambda a b.a b a$ up to β. Three more zeroes give I, then Z, then K. These identities hold without evaluating x.

Use a prefix SK program b for Q, with A denoting application. The [open-word proof](552-fold.md#rediscovering-k) gives the following substitution.

| Letter | Digits | Operation on the state x |
|---|---|---|
| A | 1110111101100110111011000011101100 | $\lambda a b.x(a b)$ |
| S | 1101100 | $x S$ |
| K | 1101111011001101110110000 | $x K$ |

By induction the translated tree pushes its denotation onto the current state. Prefix the K reset. On every input ending in the resulting word the selected element is $K Q$. For $n>0$ the expression $N(K Q)t_n$ gives Q. Its first application of the constant function drops all the other copies and the entire tail. This covers programs without a weak head, since no property of Q was used.

The suffix length is
$$
d=10+34\,\#A(b)+7\,\#S(b)+25\,\#K(b).
$$
The answer therefore occurs throughout one residue class modulo $2^d$, including its first positive representative. Every block of $2^d$ consecutive nonnegative inputs contains a hit. For any odd q, one may additionally specify any residue modulo q and replace the bound by $q2^d$. For each fixed nonnegative k this also gives one common block size $2^{10+34k}$ sufficient to contain **every** answer with at most k SK symbols.

Short special suffixes give useful test cases. The last column counts through the first exposed lambda of the result. Write $c(n)=8+12n-3\,\mathrm{popcount}(n)$.

| Answer | Suffix | First input | Exact weak-head cost on that progression |
|---|---|---:|---:|
| I | 111010000 | 464 | $c(n)+32$ |
| S | 1110101100 | 940 | $c(n)+28$ |
| K | 111010101100 | 3756 | $c(n)+32$ |

These are sufficient progressions. They do not purport to give the earliest occurrence of each answer among all inputs.

## Counting only the work the selector really does

Reduce the initial call and unfold the two Church iterators. This costs five steps. The outer iterator supplies n copies of O. Each contraction of O puts Z onto the stack. The final N follows them. The inner iterator gives a perfect tree, but **only nodes on paths to leaves 0 through n need to be opened**.

At height i above the leaves each internal node covers an aligned block of $2^i$ leaves. Exactly $\lfloor n/2^i\rfloor+1$ such blocks intersect the prefix. Each visited internal node costs three contractions for F. Neither its right tail nor its left operand is duplicated as an active call. Each cell has just one tail and selecting it uses that tail once. Thus even without sharing, the number of opened internal nodes is
$$
\sum_{i=1}^{n}\left(1+\lfloor n/2^i\rfloor\right)
=2n-\mathrm{popcount}(n).
$$
Each 1 at position j contributes $2^j-1$ to the sum of the floors. The remaining costs are three per cell and two per discarded cell for Z. The exact total through the final cell's substitution of N is
$$
5+n+3(2n-\mathrm{popcount}(n))+3(n+1)+2n=c(n).
$$

For the three small suffixes in the table, mark the entire earlier seed and the unused operand by two fresh variables. After two steps of the final N we have the suffix program applied to the unused operand. A finite head reduction takes 30, 26 or 30 further steps, respectively, and consults neither variable. The checker uses the inlined $\lambda a.a x$ for these costs. Writing $D x$ with a separate abstraction for D would introduce spurious steps.

## A lower bound that includes non-normal code

Keep F and the root syntax fixed while allowing **arbitrary** BLC terms p, o, e with only the outer numeral binder in scope.
~~~text
λn.n o (n F p n n) e
~~~
Write $p_n,o_n,e_n$ for the three fields after substituting $C_n$. Impose just the following two local requirements for distinct free t and x.

* An advance satisfies $o_n(p_n\,t\,x)=_\beta t$.
* A read $p_n\,t\,x\,e_n$ exposes x at the head, with any number of further arguments.

Require them for every positive n. In fact **testing at one alone suffices to force uniqueness within the budget**. This does not constrain a compiler that needs these laws only at large n or only on a special family of encoded cells.

There are 94 bits outside the three fields, leaving 33 bits for them. The witness costs 19, 12 and 2. Here is the full computer-assisted exclusion of all alternatives. It is included in [binary581.py](../binary581.py).

1. The cell $p_1\,t\,x$ must give a lambda at weak head. Divergence would survive adding the read argument. A persistent head t would also defeat reading. A persistent head x could only remain x when the advance demands the cell. The advance has to demand it because t is fresh.
2. On a fresh variable s, $o_1 s$ must expose s with **at least one** further argument. An exposed lambda would prevent a result of t. A bare s would return the underapplied cell, which is itself a lambda. This rules out every o below eight bits by direct evaluation.
3. For each p through 23 bits, test its weak head on t and x. Also take at most six head contractions and reject if either input has disappeared. No subsequent step can recreate the missing free variable, including in the other two fields. The least surviving cost is 15. This restricts o to at most 16 bits.
4. Test the advance of each remaining compatible pair by a head trace. The ground target t requires the exact result t with empty stack. A lambda or another neutral result cannot be converted to t. For each viable pair, generate every e fitting the remaining budget and test the read.
5. Where a trace hits its step limit, keep the candidate unless a separate proof excludes it. The [lazy flow prover](562-front.md) proves some such failures by saturating with an empty set of possible weak-head results. For this test both inert variables can be replaced by the same free success marker. Any actual successful head trace would still succeed after that replacement. No unresolved triple has been counted as excluded.

All syntax counts include redexes. With d available binders, there is one variable at cost k when $2\le k\le d+1$, plus abstractions at subcost $k-2$ under one more binder and ordered applications with child costs summing to $k-2$. Each field begins with one available binder. Summing the products of these counts over all triples of total cost at most 33 gives the first row.

| Stage | Count |
|---|---:|
| Unrestricted syntactic triples | 15,792,774 |
| Cell candidates after the individual filters | 787 |
| Advances after the individual filter | 99 |
| Pairs within budget | 2,132 |
| Pairs passing the advance test | 83 |
| Terminal tests | 133 |
| Surviving triples | **1** |

This establishes where the extra cost goes in a clean recursive solution. Any shorter solution must change some aspect of the interface, its scope of validity, or the tree construction. In particular a selector that consumes multiple cells in a single transition need not satisfy this lower bound.

## Replay

Run **python3 -B binary581.py**. It checks the source, visits all marked paths through height five, counts the literal contractions through selection on 72 inputs, checks the suffix progressions symbolically and runs the field census. The compiler accepts prefix SK strings via **binary581.suffix**. Use **binary581.sk.from_blc** to translate a closed BLC source first. Neither translation needs to normalize the target. The lower bound uses the Python census and the stated mathematical arguments, without a Lean certificate.
