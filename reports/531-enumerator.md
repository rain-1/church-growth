# 531. Every program returns in a sublinear interval

> **Later result.** [A 90-bit source](551-wire.md) now gives a shorter enumerator and a [stronger bound on the gaps](554-density.md). The 93-bit construction below is preserved as originally studied.

[Read the paper](../output/pdf/enumerator-93.pdf) · [Compiler, checks and build instructions](../paper/93/README.md) · [Original 93-bit construction](499-shorter.md) · [Comparison with earlier work](530-enumerators.md)

The original proof selected one address for each program. We can now choose **the length and the leading digits** of that address. This gives a quantitative result about where successful evaluations and genuine divergence occur.

## Statement

Use pure untyped lambda calculus, application to the left, capture-avoiding β-reduction and no η. Let $I=\lambda x.x$, $K=\lambda x y.x$, $S=\lambda x y z.x z(y z)$ and $C_n=\lambda f x.f^{[n]}x$. Expand these definitions literally.

~~~text
G = λg t x.g (g t (x S K)) (λa b.b x)
U = λn.n G I n n

000101010110000000010111100101111011001011000000001011110100111010000011000000110111000101010
~~~

**Theorem.** For every closed $P$ and all sufficiently large $N$, at least one integer $n$ satisfies

$$
N<n\le N+12 N^{863/864},\qquad U\,C_n\to_\beta^*P.
$$

We can additionally prescribe any residue of $n$ modulo any fixed positive integer coprime to ten. The threshold may depend on the target and the progression. The displayed reduction may take place under binders. It reaches the requested syntax up to α-renaming and need not follow normal order.

Consequently, for each total computable $g$, every sufficiently large such interval contains both

- an input with no weak head normal form, and
- an input $n$ whose **full normal order** result is a literal numeral $C_j$ with $j>\max(g(N),g(n))$.

The maximum in one of these intervals may still fall below a much earlier record.

## How to put a term at one leaf

Write $Z=C_0$, $L(x)=x\,S\,K$, $H(x)=\lambda a b.b\,x$. Read zero as $L$ and one as $H$ from left to right. Call this operation $V_w(x)$. By induction, $(G^{[j]}I)t\,x$ appends to $t$ all depth-$j$ descendants of $x$ in lexicographic order. The base case gives $t\,x$. Each step appends the left subtree then the right one. Thus $U\,C_n$ reduces to $C_n$ applied to all $2^n$ leaves rooted at $C_n$.

For $n\ge9$ with $n\equiv4\pmod5$, the first two leaves reduce to $K$ and $H(Z)$. Indeed $L^2(C_n)$ reduces to the $n$th term of the recurrence $a_0=S,a_1=K,a_{i+2}=a_i a_{i+1}$ because $S\,t\,u\,v$ shifts the pair to $v,u\,v$. The terms reduce to $S,K,Z,K Z,I,Z,Z,I,I,\ldots$ and stay at $I$. Further zeroes cycle through $I,Z,K,S,\lambda a b.a b a,I$. Now $C_n K(H(Z))$ skips $n$ leaves and $H(Z)$ skips another. Leaf $n+3$ is in control with $2^n-n-3$ arguments including the new first argument $Z$.

The following open reductions are verified by substitution or [check.py](../paper/93/check.py). Treat them as instructions on an arbitrary operand, even one that diverges.

| Letter | Word | Result on $x$ |
|---|---|---|
| reset | `111000` | $I$ |
| A | `101110010100110000` | $\lambda a b.x(a b)$ |
| K | `11001000` | $x K$ |
| S | `10110011000010100` | $x S$ |

Encode a letter string $w$ by concatenation as $e(w)$. For a prefix SK tree $w$, induction on the tree shows that $V_{e(w)}(x)$ reduces to $x$ applied to the expanded tree. An A takes two subtrees and assembles their application. Each letter block preserves residue two modulo five when appended to a binary integer of that residue. So a header ending in the reset and congruent to two, followed by $e(w)$, gives a value $M$ with $n=M-3$ in the required class. Leading zeroes on the path to leaf $M$ are erased by the reset. This leaf therefore reduces to the tree $w$.

## What makes the address adjustable

Use bracket abstraction from the inside out, with $[x]x=S K K$, $[x]M=K M$ when $x$ is absent and $[x](M N)=S([x]M)([x]N)$ otherwise. Induction shows the literal expansion reduces to the original syntax. In the last case the two inner abstractions reduce under the outer binder and return their respective bodies. Stop before contracting any new redex between the bodies.

Quote a word by writing $Q(w)$ for a term that supplies it as fold data. In detail let $\pi_i$ select one of A, K, S, and $J_i=\lambda t f.f\,\pi_i\,(t f)$. For each letter $i$, output A followed by the bracket-abstracted SK tree for $J_i$. Call this incomplete block $p_i$. Finish with the SK tree for $Z$. The result reduces to a nested list of the constructors ending in $Z$. Applying it to $\lambda d l x.l(d F_A F_K F_S x)$ and a seed performs one action $F_i$ per letter in order. With the three actions chosen to append $e(i)$ or $e(p_i)$, we can reconstruct a raw or quoted field. For a quotation append the final encoding of $Z$ as well.

The basic packet is `AAA` followed by $a,Q(a),Q(b),b$, with $a$ the fixed program and $b$ the target. For a prescribed prefix of $s$ digits starting with one, let $c$ be the prefix written with K for zero and S for one. Let $d$ be a word of padding letters. Now use

$$
w=\mathtt{AAAAA}\,a\,Q(a)\,Q(b)\,Q(c)\,Q(d)\,b.
$$

The first five letters apply the fixed program to four strings and the target. It can therefore reconstruct the entire encoding of $w$ before evaluating the target. Let $v$ be the binary value of $e(w)$ and $L$ its length. Starting the digit folds at zero and one yields $v$ and $2^L+v$. Read $c$ to obtain the prescribed prefix value $p$.

For modulus $q$ and residue $t$, fix $D$ with $2^D\ge320q+1$. Choose the least integer $H$ strictly between $p2^D$ and $(p+1)2^D$ satisfying

$$
H\equiv312\pmod{320},\qquad H2^L+v-3\equiv t\pmod q.
$$

The first condition fixes the reset suffix and residue. The second determines one class modulo $q$. The Chinese remainder theorem and the width of the interval guarantee a solution. Put $M=H2^L+v$. Since $L\ge2$ and the endpoints were excluded, subtracting three preserves the prefix and gives exactly $s+D+L$ digits. The program can compute $M$ using these total operations on Church integers. For the general case see [Hindley and Seldin, Theorem 4.23](https://doi.org/10.1017/CBO9780511809835.005). For $q=1$ the [implemented version](../paper/93/window.py) uses a five-way selector on $p\bmod 5$.

Finally compute $2^{M-3}-M$ by doubling one $M-3$ times and taking $M$ predecessors. This is precisely $2^n-n-3$. Apply that many nested K wrappers to the target. Each wrapper absorbs one argument without inspecting it. The fixed program can be defined before taking its own code $a$, since all operations use the four input words, with no reference to a constant for $a$. This explains why adding padding changes the number of erasures correctly.

## Exact lengths and short windows

The quoted blocks $p_A,p_K,p_S$ cost 923, 862 and 801 binary digits. A target therefore costs 941 per A, 870 per K and 818 per S including its raw copy. With $m$ nodes, $(m-1)/2$ are A and the other $(m+1)/2$ are leaves. The total is less than $906m$. The prefix costs at most $863s$ including its quotation. The fixed cost $C$ includes the code of the new program, its quotation, five applications, four end markers and the header suffix. For $q=1$ our implementation gives $C=50\,300\,096$.

Padding appears only as data. Each K adds 862 digits, each S adds 801. For any slack $r\ge688\,800$, coprimality gives $0\le x<801$ with $862x\equiv r\bmod 801$. Then $y=(r-862x)/801$ is an integer greater than $-1$. Use $x$ copies of K and $y$ copies of S. Consequently every length $k\ge C+906m+863s+688\,800$ works.

Choose $s_k=\lfloor k/864\rfloor$. For large $k$ the remaining budget is at least $k/864$ before fixed and target costs. This accommodates any given family with $m\le A\log_2 k+B$ for fixed $A,B$. Every block of $k$-digit integers with the same first $s_k$ bits contains a witness. For a $k$-digit $N$ use the next complete block. Even across a power of two the new block is at most twice as wide. The distance is at most

$$
3\cdot2^{k-s_k}\le6\cdot2^{863k/864}<12N^{863/864}.
$$

Take first $P=(\lambda x.x x)(\lambda x.x x)$. Its only reduct is itself. By confluence the application cannot reach a lambda, since a leading binder would persist in any common reduct. This proves weak-head divergence for one input in the block.

For a high score let $j$ be the digit length in that next block and compile the fixed program for $h(j)=1+\max_{i<2^j}g(i)$. Building its argument by successive doubling and digit addition takes $O(\log j)$ SK nodes. The same block therefore contains an input giving $C_{h(j)}$. Both $n$ and $N$ are below $2^j$. The normal order theorem ensures full normal order finds this numeral. This proves the claimed coexistence.

## Checks and limits

From `paper/93` run `python3 -B check.py` and `python3 -B -m unittest -v test_address`. The two identity examples have **26,863,706** and **50,995,803** binary digits. The latter starts with `101`. The SK replay reads the actual compiled code and reconstructs every digit of $n+3$ with the final arithmetic symbolic. The [companion](../paper/93/README.md) gives digests, the divergent example, and the precise boundary of each test.

These are mathematical proofs with component checks. No gigantic Church input was evaluated and no Lean verification or minimality claim is made. The exponent is very close to one and the threshold is enormous. This proves relative gaps tend to zero. It gives no practical estimate for the earliest appearance of any particular target.
