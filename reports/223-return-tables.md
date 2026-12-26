# Let the return table guess, then prove the calls get smaller

Use full β-normalization without η. Write $M=C_n=\lambda f x.f^n x$, $I=\lambda x.x$, $K=\lambda x y.x$ and $Z=C_0=K I$. A strict program takes **every** $C_n$, starting at zero, to a term with a literal Church numeral as its β-normal form.

[positive42.py](../positive42.py) implements sufficient tests of strictness. It has no table of accepted sources. The following counts are experimental results from replay on the 394 residual sources at 42 bits. Each source is assigned to its first successful rule.

| Proof | Sources |
|---|---:|
| Compressed powers under binders | 33 |
| Composition words acting on themselves | 1 |
| A forest of operators with decreasing height | 16 |
| Constant diagonal | 2 |
| Stacks of constants | 17 |
| Return tables with word termination | 24 |
| Return tables with size-change termination | 45 |
| Shorter closure colours and size change | 6 |
| Composition words with a guarded expansion | 5 |
| **Total** | **149** |

This is a mathematical argument and an executable search, without formal verification. The scores tell us about the reach of these rules on this particular set. A refusal says nothing about whether a program is strictly numerical.

## The separation that makes self-application tractable

Consider this 42-bit program.

```text
000100010110101000000101101100101101101110
F b c = c b (c b M)
P n   = F F F
```

An evaluator meets higher-order functions as *both* operands. The arguments of the two calls of c can themselves contain captured functions. Simply counting occurrences of c in the body misses the useful invariant.

The first pass computes a table answering a conditional question. **If a call returns, what can its value be?** The second pass uses that conditional information to follow every possible infinite chain of calls. On such a chain the computations *before* each next infinite call do return. So the information from the first pass is available exactly where we need it.

In this example, after the small β simplification in `tier35`, there are just 20 application cells for even $n\ge2$ and 19 for odd $n\ge3$. The answer tags are respectively even and odd numerals. Both call graphs pass size change. The earlier word grammar alone rejects the simplified expression. Zero and one are checked separately.

### A concrete machine to justify the tables

For $n\ge2$ run an eager evaluator on closed values.

* The input is a numeral value. Identity has its own value. An unused binder is evaluated eagerly to a constant carrying its body's value. Other abstractions become closures with their live captures.
* Evaluate **both** children of an application before calling the operator. A constant returns its stored value, identity its operand. A closure evaluates the body in the extended environment.
* A numeral $C_m$ acting on $C_q$ returns $C_{q^m}$. Acting on identity or on a constant preserves it. Acting on an ordinary closure g produces its composition power $P(g,m)$. Acting on a power multiplies the count. Applying $P(g,m)$ to y makes m successive calls of g starting at y.

Here $P(g,m)$ stands for $\lambda z.g^{[m]}z$. These finite operations respect β-equivalence. In particular every represented value has an abstraction as its head, and repeating one of these actions on a constant still gives that same constant. A finite derivation returning a numeral or the constant with payload I therefore proves the claimed normal form by confluence. Eager failure would not imply β divergence.

### The finite return calculation

`Flow` stores numeral indices and power counts modulo 2 or 6. Every index or count here is at least two. Exponentiation is well-defined on these residues for positive exponents, as one sees separately modulo 2 and 3. Multiplication is immediate. A closure tag contains its body and a small colour computed from the tags of its captures. The colour uses a short prefix and then a periodic fold. It need not encode the actual height. Its only purpose is to keep some environments apart. Every environment producing that tag is included. A separate constant tag retains the payload. Overly deep constants or oversized rows abort the search.

The work queue starts at the output. It adds captured environments to closure rows and possible results to demanded application rows. A consumer of a growing row is rescheduled. For a power with residue r modulo m, put $s=2+((r-2)\bmod m)$. Include the results of s calls on the operand and close this row under a further m calls of the base. This covers every actual count $s+jm$ by induction on j.

At saturation, induction on **finite** concrete evaluation proves inclusion in these rows. For an application, first use the two smaller evaluations, then the closure body or power rule. Each new closure's live captures have an entry in the environment row by construction. Empty rows convey no evidence of termination. In particular a finite table can be built for $(\lambda x.x x)(\lambda x.x x)$.

### Proving termination from the same cells

Define the actual height h by the following equations.

$$
\begin{aligned}
h(I)=h(C_m)&=0,\\
h(Kv)&=1+h(v),\\
h(\text{closure with captures }V)&=1+\max(\{0\}\cup\{h(v):v\in V\}),\\
h(P(g,m))&=h(g).
\end{aligned}
$$

The distinction between the last two lines is important. Looking inside an environment gets a strictly smaller value. Iteration of an operator can increase the work immensely without increasing its height.

For a demanded cell $(x,y)$ with closure or power operator, use the three sizes

$$S(x,y)=(h(x),h(y),\max(h(x),h(y))).$$

A row compares an intermediate height to each size, with entries unknown, $\le$ or $<$. For an actual numeral or I the first and third comparisons are strict because the operator of such a cell always has positive height. The second is strict if y is neither a numeral nor I. A new constant or closure adds one above the maximum of the required payload heights, so a strict comparison becomes weak and a weak one is forgotten. Extracting a payload turns either known comparison into a strict one. A maximum inherits the weaker of its two comparisons.

Infer a row for the height of **every finite result** of each cell. Start by proposing three strict bounds everywhere. Replay the bodies using these proposed summaries for subcalls. In a call from $(x,y)$ to $(a,b)$ the three rows for $a,b,\max(a,b)$ form a matrix comparing the child's sizes with the parent's. Transport a proposed result row through it by composing known inequalities, using strictness if either link is strict, and taking the strongest available path. Weaken the candidate to what every possible returned value supports, and repeat until stable.

Why can these recursive summaries start so optimistically? The final inequalities are checked against all branches. For a finite returning derivation, assume them only for *smaller finite subderivations*. For a power, the first s calls are explicit. If the count is longer, its prefix of length m less than the full count is a smaller evaluation of the same abstract cell. This proves the summaries by induction on finite work even for a cell whose evaluation might not return.

Retain the matrices for actual recursive calls found in this replay. For a power the edges go to invocations of the base operator. Its shorter-prefix argument above is a proof device. An actual power repeats the operator only finitely often. If a concrete computation were infinite, there would be an infinite chain of these calls, because each body has finite syntax and each power a finite count. Select the first nonreturning subcall at every stage. All preceding subcomputations are finite, so the return bounds and tags used to generate that edge apply.

Close the finite graph under composition of these three-by-three matrices. For each idempotent path matrix from a cell back to itself require a strict diagonal entry. To see the test suffices, on an infinite chain take an infinite subsequence visiting one cell. Colour each pair of visits by the matrix of the intervening segment. The infinite Ramsey theorem for pairs gives an infinite subsequence with a common colour E. Three visits yield $E^2=E$. The strict diagonal then supplies an infinite decreasing sequence of natural numbers. This contradiction proves termination. A budget exit never counts as success.

The first pass uses colours with an initial segment of length two and period two or six. `prove_tail` retries with initial segment and period $(1,2),(0,1),(0,2)$, with parity for the counts. Shorter colours can merge more cases, making some graphs feasible under the same search budget. Six more proofs succeed this way at 42 bits. No arithmetic premise or termination check is changed.

### When the word proof wins instead

Here the graph above misses a proof. Both parity classes give 13 cells on the simplified source and the return tag $K I$.

```text
000001000101101000100111000000101110100010
P n z = (λc.c c I) (n (λc d.c d I))
```

The alternate gate is `word_bound.prove`. We need to justify **eager** termination, including erased operands. The mere existence of a normal form would leave a hole here.

Read the [word rules](169-words.md) on the concrete machine just defined. An operational word is a value implementing a finite instruction list. The instructions are a numeral action, append v (call the current value on v), or reset to v. Payloads are operational words of strictly smaller depth. Implementation means that whenever execution of the list on a given concrete operand finishes, the value acting on that operand finishes with the same result. Empty lists act as I. Composition powers implement repetitions of a list. For actual numeral values this follows from multiplying composition counts and the identity $(q^u)^v=q^{uv}$, and for constants and identity it follows by direct execution.

The application argument of note 169 proves finite *execution* in this interpretation. First run all words on lower-depth inputs. Numeral actions repeat lists, a reset supplies a lower value, and an append asks for an already justified application of lower words. Now on a top-depth input the initial numeral actions only repeat the list. The first reset or append puts the computation in the preceding lower-input situation. Thus words act totally on words. A word also sends an eager total map on words to another such map. Until a reset or append the map is only repeated. An append calls this map on an already computed word, and thereafter ordinary word execution suffices.

For clarity, the interpreter's rule checks give the following induction on a successful abstract derivation.

* A lambda closure stores evaluated captures. Calling it uses the derivation for its body. The unused-binder rule actually visits the body with a dummy argument. Each ordinary application visits both subtrees, including the operand of a constant. For $\lambda x.Hx$ with x absent from H the rule first proves evaluation of H. The delayed evaluation inside the closure therefore succeeds whenever needed and gives the same action.
* The one-hole word test follows the application path to the variable. Every off-path subtree is independent of it and is checked by **running** the subtree and testing its value as a word. When the path lies on the right, execute the path then the left word. When on the left, execute the path then append the checked right payload. This checks even a prefix whose eventual result a later reset discards. The eager computations of independent branches can be repeated or reordered since they are known to terminate.
* The abstract map tests on words or numerals require a successful symbolic call at the entire input class. Interpret these as total maps for the eager operation, with actual returned values in the required class. For an unknown count the proof may run up to two initial steps and then requires an invariant containing the current operand and preserved by the operator. Every remaining step is finite by induction on the count. Multiplying nested counts still leaves at least two copies.

Consequently the word gate gives a terminating eager computation to a value, while the independent return table constrains that value to be a literal numeral. This alternative needs no decreasing matrix on the merged graph.

## Compression beneath lambdas

`compressed` works directly on syntax, including open subterms. It represents an unknown index $k\ge2$ by its residue modulo 1, 2 or 6. A second symbol represents a composition power $P(g,k)$ with that count. Distinct occurrences may vary independently. Zero and one remain their explicit lambda terms. This last distinction keeps a bare identity out of the numeral class.

The rules use the power identities of the concrete machine, along with the following observations.

1. For a rigid variable f, adjacent iterates combine by addition. A single f followed by another f already licenses a count of at least two. This needs the same rigid variable at both sites. Two unknown numerals with equal residues would not suffice.
2. $\lambda f.P(f,k)$ is a numeral. The reduction of $\lambda x.H x$ to H is used only when x is absent from H and H is already a lambda or a symbol with an abstraction at the head. Expanding that head makes the identity a β fact.
3. To evaluate $P(g,k)x$ for a lambda g, take the least allowed count s and check a further full period of m steps. If the two resulting abstract expressions are identical, the set they represent is invariant under another m steps. Induction covers all counts. If they differ, the unreduced power application can survive as syntax.

Each rewrite preserves inclusion of the represented terms up to β-equivalence. In particular movement under a binder uses capture-avoiding substitution and merging possible indices only enlarges the representation. A verdict requires a numeral at **all** representatives including zero and one.

For example, both $\lambda b c.b(M b c)$ and $\lambda b c.M b(b c)$ are $C_{n+1}$. The method detects the two orders of the adjacent iterates. Ten of the 42-bit holdouts hide these leaves inside application trees. It also handles the three trees below with $A=C_3$, where even a small input can require a huge literal output.

```text
(λa.a (λb.b (b a))) A
(λa.a (λb.b b a)) A
(λa.a (a (λb.b a))) A
```

## A composition algebra closed under self-application

```text
010001011010100000011100111000011100111010
A g x = g (g (λz.x (x z)))
P = A A A
```

Allow positive Church numerals and builders $A_{r,c}=\lambda g x.g^{[r]}(C_c x)$ with $r\ge0,c\ge1$. Take all nonempty composition words in these letters. They are closed under application. Indeed, a positive numeral on a word just repeats it, and a builder on a word W makes the composition of r copies of W after $C_c$. For a composite operator perform those actions in order. All these terms have an abstraction at the head.

Every such word maps **all** Church numerals to numerals. A positive numeral on $C_n$ gives $C_{n^m}$ for the appropriate positive m. The builder on $C_n$ gives $C_{c n^r}$ since composing two Church numerals multiplies their indices. These statements also hold for $n=0$, with $n^0=1$ for zero copies. This distinguishes the two operations in the proof. Application of numerals gives exponentiation while composition gives multiplication.

`composition_tree` permits arbitrary application trees, including trees written with a lambda that copies its operand. For the displayed example put $B=C_2$. In execution order $A A$ gives $[B,A,A]$. Acting on A, the first letter makes $[A,A]$ and each subsequent A prepends B to two copies of the previous word. Thus even this self-application computes by an ordinary finite sequence of squarings and doublings.

### Five bracketings, two functions

A second kind of letter survived all the earlier tests.

$$
H_{m,r}=\lambda g x.g^{[m]}(\lambda z.(g^{[r]}x)z),
\qquad m\ge0,\quad r\ge1.
$$

Every letter, including this new letter, yields an abstraction on **any** input, even a rigid variable. This follows by reducing the first binder of the letter. Any nonempty composition word W inherits that property from its outermost letter. In particular $W^{[r]}x$ already has an abstraction as its head. We may therefore reduce the expansion around it by β-equivalence. It follows that $H_{m,r}W$ is the composition of $m+r$ copies of W. And $H_{m,r}C_n$ is $C_{n^{m+r}}$, including zero. The same application-closure proof goes through. The recognizer checks the inner iterate is nonempty, since x on its own need not have an abstraction head.

Take $H=H_{1,1}$. On composition powers of this letter we obtain

$$
H^{[s]}H^{[t]}=H^{[t\,2^s]},\qquad
H^{[s]}C_n=C_{n^{2^s}}.
$$

The first equation follows by doubling the number of copies of H at each of s actions. The second follows by squaring the numerical index at every action. Thus we can read all five programs off a tiny calculation. Start each leaf at 1 and combine children s and t by $t\,2^s$.

| 42-bit rank | Program | Copies of H | Output index |
|---:|---|---:|---:|
| 421843856 | $H(H(H H))$ | 8 | $n^{256}$ |
| 421869578 | $H((H H)H)$ | 8 | $n^{256}$ |
| 421955318 | $(H H)(H H)$ | 8 | $n^{256}$ |
| 422075354 | $(H(H H))H$ | 16 | $n^{65536}$ |
| 422101076 | $((H H)H)H$ | 16 | $n^{65536}$ |

Although H itself is not a literal Church numeral, its entire action on this class is exactly the doubling operation on composition lengths.

## Forests of decreasing operators and a constant diagonal

For `marked-forest` use the height proof of [note 170](170-blocks.md) and the table rules of [note 191](191-marked.md). A leaf can be I, $K M$, a numeral tree on M, or a tower
$$X_0=S,\qquad X_{i+1}=\lambda b.E(X_i,b,M).$$
The seed S is I or a numeral tree, optionally under constant wrappers. The height is a nonempty product of indices of numeral trees. At $n\ge2$ these indices are at least n and have n's parity. Thus the height has the same parity and is at least two.

The checker admits only the decreasing syntax. Mark b by 2 and static expressions by 0. An application with right mark 2 needs a static left and retains 2. Other nonstatic applications have mark 1. Require a final 1. Insert intermediate heights for static constant wrappers and the reversal $\lambda z.z X_i$. At any maximum height d, operators at d on lower arguments use only lower data. On arguments at d, work up through the operator heights. Operations still taking a possible top argument have a static operator from lower down. All mark-1 results are below d. This proves finite evaluation including powers by the two inductions of note 170. Distinct towers may be interleaved by level, since each step refers only to the same tower's predecessor and fixed data. Their final application tree is therefore covered by the same height argument.

The implementation compiles the entire application tree into one table, requiring an unambiguous step per seed. It records exact levels 0 and 1 and then the two parities. The predecessor of an even level at least two might be 1 or a higher odd level. Both are included. Numerals and nonsingle power counts carry residues as in the return table. Saturation covers every finite derivation. All returned tags must be numerical in each parity class.

One other family has a particularly short proof. Set $X_0=S$ for a numeral tree S and $X_{i+1}b=b(b(K X_i))$. Then
$$X_{i+1}(K v)=v.$$
Hence $X_{i+1} X_{i+1}=X_{i+1} X_i$. For $i\ge1$ this last expression is $X_i X_i$ by the same identity. At the bottom $X_1 X_0=S(S(K S))=K S$. Therefore **the diagonal is the same constant at every positive height**. The rule `constant-diagonal` permits an arbitrary final operand in $X_h X_h T$. It disappears without any need to evaluate T.

## A counter implemented by unused binders

Write $K^{[j]}v$ for j nested constants around v. For a stack whose bottom is a numeral of index at least two let its depth be j. Acting on another such stack gives depth
$$
i\star j=\begin{cases}
i-1 & i>0,\\
j & i=0.
\end{cases}
$$
In the second line the numeral acting on a constant preserves it, and acting on a numeral produces another numeral.

Consider $X_0=M K$ and $X_{i+1}c=c(X_i c c)$. The answer is $X_n M$. On numerical inputs the initial return depth is n. If the old operator has return depth at most k on all these inputs, the new one has depth at most $\max(k-1,0)$. Here is the full `stack-maps` inference. An application tree on c and M has depth zero. An old call on any such tree has depth at most k. Combine arbitrary previously verified subtrees by application. The bound stays k, and if the right subtree has the improved bound then the whole application has it by the two cases of $\star$. The checker requires this improvement at the root. A product of tree counts supplies at least n steps, giving depth zero.

The other stack rules have elementary clocks. Write Q for the product of the tree counts in the iterator.

* `stack-parity` starts at depth n over a numerical bottom. $b\mapsto b b$ and $b\mapsto b(\lambda z.b z)$ decrease positive depth and preserve zero. The second equality is valid because b has a lambda head. $b\mapsto b(K b)$ instead swaps zero and one once it reaches zero. Since $Q\ge n$ and $Q\equiv n\bmod 2$, all three finish at zero.
* `stack-identity` starts at the function $K^{[Q]}$. The first application to I gives $K^{[Q]}I$, the next $Q-1$ applications to I leave $K I=Z$. The checker requires exactly the same tree factors in both clocks. It also allows $M I$ in place of I.

The remaining rules use $Z_j=K^{[j]}I$ and $Q=n^r$ for positive r. The first call acts on M. The checker recognizes $Z_Q$ by finding K under exactly r nested applications of M and then an application to I. Further outer applications of M preserve the result. In doing this it uses $M I=I$, $M Z=Z$ and $\lambda c.b(K c)=K$ for $b=M$ or I.

* `stack-one` checks that each subsequent update applies b to one argument, possibly under further copies of M. On positive depth this removes one wrapper. After $Q-1$ updates the answer is $Z_1$.
* `stack-two` checks two arguments with the last equal to I or $M I$. At $j\ge2$ the update removes two wrappers. At $j=1$ it gives I. The checker verifies separately that at zero it gives $Z_1$. Require even r. If n is even, $Q$ is divisible by four. From $Z_Q$ it takes $Q/2$ steps to reach zero and the remaining $Q/2-1$ steps are odd. If n is odd, $Q\equiv1\bmod4$. It takes $(Q-1)/2$ steps to reach one and the same even number of steps remain. Both paths finish at one.
* `stack-recharge` uses $b\mapsto b(M K I)$. Its first call on M gives $Z_n$. Each positive depth decrements by one and depth zero returns to n. For odd r, $Q=n^r\equiv n\bmod(n+1)$, so after the first call the remaining $Q-1$ steps leave depth one.

In all rules with a tail hypothesis the exceptional inputs zero and one are separate direct β checks. In particular a tail identity cannot license an η-short result in that prefix.

## Replay and limits

Run `python3 -m unittest -v test_positive42`. It checks all 394 sources from the original ledgers, generated variants, the two complementary flow examples, and refusals including a self-loop. On a separate bounded direct replay of all 149 successes, 460 of the 745 inputs with $0\le n\le4$ produced a literal numeral within 50,000 interpreter steps. The other 285 exceeded that budget. That experiment is a cross-check only. None of those timeouts is used as evidence in either direction.

The proof search can fail because compression loses equality, different captured environments share a tag, the decreasing quantity lies outside the three tracked sizes, or a search budget runs out. These rules settle numericality alone. They do not order the resulting growth rates.
