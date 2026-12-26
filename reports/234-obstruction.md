# How many identities before a numeral appears?

**Three 42-bit programs have a normal form on every Church input. They return a Church numeral exactly at 0, 1 and 2.** At input n ≥ 3 the output needs exactly n−2 further identity operands to become a numeral. We can calculate this distance without knowing even one digit of the final numeral.

Use full β-normalization up to α-renaming, without η. Write $M=C_n=\lambda f x.f^{[n]}x$, $I=\lambda z.z$, $K a b=a$, $Z=K I=C_0$, $R a b=b a$, $D a=a a$. Brackets denote repeated unary action. The strict test demands a literal Church numeral at **every** input, including zero. The same [automatic prover](../obstruction42.py) handles several positive families below. These are mathematical proofs with executable tests, without proof-assistant verification.

## The three programs

Write each as $\lambda M.(M\,H\,M)\,M\,M$. The row counts from one in the original [42-bit frontier](../results/42/frontier.csv).

| Row | H a b | BLC |
|---:|---|---|
| 311 | $\lambda c.b((b\,a)c)$ | `000101010110000000011100101110111010101010` |
| 312 | $\lambda c.(b\,a)(b\,c)$ | `000101010110000000010111011100111010101010` |
| 320 | $a(\lambda c.b(a\,c))$ | `000101010110000001110000111001111010101010` |

The similarity of rows 311 and 312 is visible in the syntax. Row 320 looks rather different. It calls the old state on a new function. All three are doing the same thing to a particular integer.

## A calculus of hereditary composition words

A word is a finite **nonempty** composition of letters. Composition of functions is ordinary composition, $(A\circ B)x=A(Bx)$. A singleton letter can stand by itself. A word's rank d is the maximum of its letter ranks.

* A positive numeral is a letter of rank zero.
* A builder takes x to a nonempty composition of factors. Each factor is x itself, a fixed word V, or the application $x\,V$. Require at least one bare x and at least one factor involving a fixed V. The rank is one plus the maximum rank of the fixed words, which are built first. Repetition and mixing of all three kinds are allowed.

For instance $B_V x=x\circ (x V)$ and $T_V x=x\circ V$ are both builders of rank $1+d(V)$. Application and composition have **different** rank formulas.

$$
d(A\circ B)=\max(d(A),d(B)),\qquad
d(A\,B)=\max(d(A)-1,d(B)).
$$

Here the second equation includes the assertion that the result is β-convertible to a word of that rank. For now take d to be a property of the constructed representation. We prove below that β-equivalence itself detects d.

To prove the application law, let $a=d(A), b=d(B)$. Induct lexicographically on the pair $(\max(a,b),\min(a,b))$. Execute the letters of A from right to left, starting at B. A numeral repeats the whole current word a positive number of times, preserving its rank. A builder acting on W needs some applications $W V$. Each such V has rank at most $a-1$. The rank of W at this point is at most $\max(a-1,b)$. If $a>b$ both ranks in the subcall are strictly below a. If $a\le b$ the larger is at most b and the smaller is strictly below a. This proves that **every** subcall is justified, including after earlier letters have changed the operand.

Now $d(W V)=\max(d(W)-1,d(V))$. The bare copy of W in the result preserves its rank, and each V contributes its rank whether used directly or behind W. Thus a builder of rank j updates the state rank r to $\max(r,j-1)$. Folding the entire list proves the law. This extends [composition by copying](223-return-tables.md) to builders that themselves perform applications on previously constructed words.

## The identity experiment

A rank-zero word is a positive numeral because composition of numerals multiplies their indices. Such a word applied to I gives I. Conversely, a word W of rank $d>0$ applied to I gives a **nonempty word of rank $d-1$**. Until the first builder the state stays I. That builder replaces each $I V$ by V, retains every fixed V and drops the identity factors from the composition. At least one fixed word occurs. Later letters obey the application proof above, giving precisely the claimed maximum. Deleting identity factors around a singleton is valid because every letter in the original calculus has an abstraction at its head, so $\lambda z.Vz=V$ by β-conversion here.

No word equals I. At rank zero this follows from the literal two-binder normal form. At a positive rank equality to I would imply that applying I gives I again, contradicting the preceding assertion at smaller rank. Since every Church numeral, including zero, applied to I gives I, no positive-rank word is a numeral. The first numeral along $W,W I,W I I,\ldots$ is exactly d operands away. In particular two representations cannot assign different ranks to β-equivalent words.

## Even the nonnumerical answers normalize

This extra conclusion needs a proof. A successful application to I alone would not give it. Temporarily admit extra rank-zero letters consisting of **neutral normal forms**, a free variable applied to zero or more normal forms. They are used only in this proof. For these enlarged words we claim two statements at each rank bound r.

1. Every such word normalizes.
2. Application still gives a word of rank **at most** $\max(a-1,b)$.

Prove the two statements in this order at each r, assuming both for smaller r. For the first statement we can treat a bare neutral letter directly. Every other word exposes an abstraction, so it suffices to normalize its application to a fresh variable f under the binder. This uses β-conversion on an actual abstraction.

At rank zero execute the word on f. The current value y normalizes and $y\,z$ normalizes to a neutral form for every normalizable z, initially because $y=f$. A neutral letter g sends y to the normalizable neutral $g\,y$, preserving this invariant. A numeral of index k sends y to $\lambda z.y^{[k]}z$, which normalizes under its binder by the invariant and acts on any normalizable argument by k such calls. This proves the base.

At positive rank r the same execution starts from the neutral letter f of rank zero. Throughout, the state is a word of rank at most $r-1$. Indeed the fixed payloads of any builder have rank at most $r-1$ too, so **all** its applications use the second statement at smaller rank. Composition and repetition stay within that bound. A neutral letter applied to the state gives a new neutral letter after normalizing the state by the first statement at smaller rank. Thus the whole action on f normalizes.

Now prove statement 2 at r by the same sorted-pair induction as the application law. A neutral action can always normalize its operand by statement 1 just proved, returning a rank-zero neutral. The other cases use only the upper bound. In this extension retain actual composition lambdas, even when a neutral letter is present. No arbitrary η-contraction is needed. This completes the simultaneous proof. It makes no claim about strong normalization of every reduction sequence.

## Reading the input in the rank

At $n\ge1$ put $A_0=M$, $A_{i+1}=H A_i$. For rows 311 and 312 the next word is a single builder, with payload $A_i$. For 320 the next word is $A_i\circ T_{A_i}$. Either way $d(A_{i+1})=1+d(A_i)$. Thus $d(A_n)=n$. The two terminal operands M each lower a positive rank by one. The final rank is $\max(0,n-2)$.

At zero the result is $Z Z Z=I Z=Z$. Thus all three programs have the stated exact numerical domain. As a different example, rows 194 and 195 start with the builders of the first two shapes with payload M and take n self-applications before applying M. Self-application preserves rank, so the final M suffices. The resulting numerical indices can be very large even though every intermediate rank is one.

### Search procedure

The recognizer `rank` works on the input abstraction with de Bruijn environments. The oldest entry is M. A lambda whose body is a left prefix acting on the wrapped variable can factor out a fixed word by composition. The remaining two-binder builders are read one factor at a time down the right spine. In a supposed fixed payload the two new binders are forbidden. This prevents a false decrease in the application proof. The checker uses only the original calculus, without the temporary neutral letters.

An ordinary application uses the rank formula. A syntactic abstraction can instead be evaluated by entering its body with the operand rank. An input numeral iterating such a body admits two calculations.

* For a **fixed input**, explicitly perform that many integer updates. The search tries one to five. Only an **exact** positive rank proves rejection.
* For **all positive inputs**, use rank upper bounds. After the first application look for a bound z that is preserved by the same body. If the next bound exceeds z, try the larger bound. Every preceding state then has rank at most that bound too. An invariant justifies all remaining iterations. Only an upper bound of zero proves strictness on this tail.

The formulas for composition, application and builders are monotone in the supplied ranks. The invariant argument therefore works for every term represented by the bound. Failure to find a representation or an invariant within budget is inconclusive.

## Unwinding two-argument transformations

The second part of [the search](../obstruction42.py) uses the same positive-input convention and a different set of sufficient rules. The small exact inductions here state the assumptions used by the syntax checks. The code tries the original program and its β-simplification. For every positive verdict, input zero must independently pass [the graph reader](224-relay.md).

Let $H a b=a (W b)\,U(b)$, where U is a possibly empty **list of operands**. Put $X=H^{[k]}$, $b_j=W^{[j]}b$. Ordinary induction gives

$$
X a b=a\,b_k\,U(b_{k-1})\,U(b_{k-2})\cdots U(b_0).
$$

All clocks k are positive. The checker peels nested numerals and multiplies their indices. A homogeneous application tree in M is positive since $C_i C_j=C_{j^i}$ for positive indices. Equality or inclusion of factor multisets proves equal or ordered counts. An empty product means a bare map, used once.

### Fixed arguments

For $W=I$ the same list U is repeated k times. If b and each member of U are positive numerals, so is the answer for a positive numeral a, I or a positive power of D. The list grammar allows b itself, $\lambda z.b z$ and independent numerals. For $a=X$, the first operand from U, if present, lets X operate again on b and that operand, appending only numerals. With U empty one gets $\lambda z.b z=b$. This covers `positive-word`.

When $U(b)=[b]$, choosing $a=K^{[k]}$ removes exactly k wrappers, even if $b=Z$. In the `even-duplication` variant $X X b$ gives the left-associated product of $2k+1$ copies of b. For $b=K T$ with T positive the product alternates b and T, since $T(K T)=K T$. Thus it ends at b, and one last argument gives T. With $U(b)=[Z]$, $a=C_k$ and $b=K$, the expression $X C_k K$ yields $K Z$ by applying $K^{[k]}$ to Z followed by $k-1$ further operands. A final operand yields Z.

With $U(b)=[K b,b]$ and b positive, $X X b$ starts by calling $X b(K b)$. This gives $b(K b)$ followed by k pairs $K(K b),K b$. The start gives $K b$ and each pair preserves it. The next b gives b. Each remaining pair $K b,b$ restores b. This is `alternating-word`.

### Changing arguments

With $W=K$ and U empty, $a=D^{[h]}$ for $h\ge k$ removes the k wrappers and does any remaining self-powers on the positive b. At $h=k$ even zero works. This and the matching K rule above are `paired-pop`.

Now allow one or more copies of b in U. Suppose b is positive. For a positive a or I the state $a(K^{[k]}b)$ is $K^{[k]}b$. For $a=D^{[h]}$ with $h\ge k$ it is positive numerical. At each subsequent height j the incoming state is a positive numeral or $K^{[i]}b$ with $1\le i\le j+1$. The next operand $K^{[j]}b$ leaves height at most j. The final state is therefore numerical. With $b=I$ and a positive, the same argument works if the list can also include fixed I operands. The final state I returns the last positive argument unchanged. These are `descending-word` and `identity-descent`.

For one copy in U, expand $X X b$. After the first expansion the head is X followed by $b_k,b_{k-1},\ldots,b_0$. Expanding again yields $b_k$ followed by $b_{2k-1},\ldots,b_0$. Exactly k arguments are erased. This leaves $b\,b_{k-1}\cdots b_0$, numerical by descent. This reduction to the shorter expression works for arbitrary b. Hence $X(X X)b$ first uses it at $b_k$ and erases another k arguments, giving the same expression. This proves `double-descent`.

For $W=R$ and U empty, $X X=C_1$ by [matched reversals](231-cancel.md). This also gives `reverse-square` since further positive iterations of D preserve $C_1$. Whenever the above rules prove a function maps **every** positive numeral to a positive numeral, `iterated-word` allows arbitrary positive numerical iteration from a positive seed.

## Other probes

Here $S_i$ denotes the successive values inside the input's loop. The numbers are original 42-bit rows. Variables not shown changing are fixed throughout.

* **88 and 89.** Start $S_0=K M$, $S_{i+1}b=b S_i b$. Each $S_i$ fixes M and $S_i S_i=M$ by [the depth comparison](229-depth.md). For $V b=K(b b)$ we get $S_{i+1}V=M$. For $V b=b b b$ we get $S_{i+1}V=M S_i V=S_i^{[n]}V=M$ by induction from $S_0 V=M$.
* **91.** From $S_0=K M$ let $S_{i+1}b$ append an even positive number l of copies of $S_i$ to b. Simultaneously $S_i M=S_i S_i=M$. Both hold at zero. From M, a pair of $S_i$ returns M since $M S_i S_i=S_i^{[n]} S_i=M$. This proves the fixed point at the next level. Expanding $S_{i+1} S_{i+1}$ yields $2l$ copies of $S_i$ in a left-associated product. The first two give M, the rest are paired. A terminal R also gives M after the first level, since $R S_i S_i=S_i S_i$.
* **93.** From $S_0=K M$ let $S_{i+1}b=M b S_i$. Then $S_{i+1}I=S_i$. At level n the operand $\lambda z.z I$ supplies n copies of I to $S_{n-1}$, reaching M.
* **104 and 107.** From $S_0=I$, $S_{i+1}b c=S_i b(K c)$ gives $S_i Z=Z$ by induction. From $S_0=D$, $S_{i+1}b=S_i(K b) S_i$ gives $S_{i+1}b=b S_i$, first by direct reduction, then by induction. Taking $b=K M$ suffices.
* **117.** From $S_0=M$, $S_{i+1}b=S_i R I I$. At level one the answer is the constant wrapper of $R^{[n-1]} I$. Every further update removes two reversals until reaching I, which stays fixed. The answer at n is Z.
* **118 and 119.** From $S_0=M$, the update is a positive number of copies of a constant function with value $\lambda c.S_i D(K c)$ or $\lambda c.S_i K c c$. Positive composition powers of a constant equal that constant. Thus $S_i$ at $1\le i\le n$ is K applied to the $(n-i)$-fold power of D or K respectively, where the zeroth power is I. The first step uses $D(K c)=c$ or $K c c=c$ and each subsequent step consumes one more copy. At n the result is Z.
* **233.** From $S_0=M$, $S_{i+1}b=b(b(K S_i))$. Then $S_{i+1}(K S_i)=S_i$, so $S_{i+1} S_{i+1}=S_{i+1} S_i=S_i(S_i(K S_i))$. For $i\ge1$ this gives $S_i S_i$ since $S_i(K S_i)=S_i$. At zero it gives $M(K M)=K M$. The final expression $S_k D M=(S_{k-1} S_{k-1}) M$ is therefore numerical, including $k=1$.

## Replay and limits

Run `python3 -m unittest test_obstruction42` and the current census dispatcher. The tests exercise exact rank through twenty, reject invalid clock and variable assumptions and compare small graph reductions when available. Independent replay on the [214-case checkpoint](https://github.com/rain-1/church-growth/blob/6be61a1/results/strict42.csv) gave **33 positive and three negative decisions** at 42 bits, plus 14 and 19 positive decisions at 43 and 44 bits. These counts precede overlap with other new procedures. The three negative witnesses concern literal output shape. No divergence inference follows from positive rank, and the rank grammar deliberately excludes builders that can erase the entire input word.
