# Can a prover discover which neighbours it needs?

Row 38 at 42 bits is `000100010110110100000010110110010111010110`. On the literal Church numeral $M=C_n=\lambda f x.f^{[n]}x$ it gives

$$
X_0=M,\qquad X_{h+1}b=(b X_h)((X_h b)X_h),\qquad
P(M)=(X_n M)((M X_n)M).
$$

We use full β-normalization up to α-renaming, without η. [Every input normalizes](239-feedback.md). The question is whether every answer is literally a Church numeral. Zero and one pass by direct reduction.

**The new sufficient condition is all positive.** Put $B_i=X_{2i}$ and $A_i=X_{2i+1}$. Write $R(a,b)$ if both $B_a B_b$ and $B_b B_a$ give numerals. For fixed $n\ge H\ge2$ suppose

$$
R(i-3,i)\quad\text{for }i\ge7,\quad i\bmod 3\in\{0,2\},\quad 2i+2\le H.
$$

Then for every $i\ge1$ with $2i+2\le H$, **any positive number of applications of $B_i$ to $A_i$ gives the same height**, namely $2i-5$ for $3\mid i$ and $2i-1$ otherwise. By [the simultaneous induction](241-neighbours.md) the numerical column holds through H. Taking $H=n$ proves the desired result for input n under the stated hypothesis.

Thus a counterexample would require two unpowered even levels **six actual heights apart**, with one giving a nonnumerical result on the other. We need no conjectured negative applications and no assumption at all on the third residue. The threshold is significant. $R(3,6)$ fails. The remaining positive assertions are open for unbounded heights.

## How to derive a symbolic law

[The prover](../stabilize42.py) works with indices such as $i-2$ and $j-1$. Brackets denote composition powers. Use the block convention of [note 241](241-neighbours.md), with 1 meaning one copy and L a count at least n with n's parity. Assume the numerical column, predecessor and diagonal laws already hold through the levels in use. The induction below explains why these facts are available before invoking the prover.

A call records all comparisons it uses and the lower bounds to keep every index positive. The following are the instructions. They specialize the exact equations of [note 244](244-band.md).

* `step(i,j,q)` returns the index of the long odd block $B_i(A_j^{[q]})$. On $R(i-1,j)$ return $i-1$ immediately by [the matching rule](243-algebra.md). Otherwise compute $x=A_j^{[q]} A_{i-1}$ and $y=A_{i-1}(A_j^{[q]})$ by `pair`. Each answer is numerical or a long even block. Compute the odd index of $y A_{i-1}$, then the index after x acts on that long answer. A numeral preserves the index. A long even block invokes `power`.
* `cycle` starts with `step`, then always uses flag L. Accept only if two consecutive symbolic answers are identical. Record the path through the first occurrence of that final index. Its length is a sufficient iteration count since the same transition holds on every long block at the fixed index. `power` returns that last index. We record the maximum count needed anywhere in the proof. Every application here needs at most two copies, hence a long power suffices.
* `pair(i,j,p,q)` computes the even answer $A_i^{[p]}(A_j^{[q]})$. It is numerical if $R(i,j)$. Otherwise put $t=$ `step(i,j,q)`. The first copy yields a long $B_t$ block if $R(i,t)$ and a numeral otherwise. A numeral stays numerical. For p long and a positive first answer, this prover handles $t=i-1$ only. It also requires a successful `power(t,t,1)` where 1 denotes the **single** flag. The result after the second copy is then a long $B_i$ block, preserved by all subsequent copies.
* `even(i,j)` decides numericality of $B_i B_j$. Expand it as $(B_j A_{i-1})((A_{i-1} B_j) A_{i-1})$. The first factor has index `step(j,i-1,1)`. The second has the index of a long $B_{i-1}$ power on $A_{i-1}$ if $R(i-1,j)$ and index $i-1$ otherwise. Both odd factors are long, so use `pair` with both flags L. To establish R, check both orders. A single negative answer suffices to refute R.

For the special long case in `pair`, we must justify that $B_i$ and a long $B_t^{[s]}$ match. The powered operator sends $B_i$ to a numeral by the even-powers lemma. In the other direction, since $t=i-1$,

$$
B_i(B_t^{[s]})=(B_t^{[s]} A_t)((A_t B_t^{[s]}) A_t).
$$

The predecessor property makes $A_t B_t^{[s]}$ another long $B_t$ block. The orbit proof gives the **same odd index** for both factors despite the unrelated counts. Their product is numerical by the diagonal and column laws. The even-operand rule of note 243 applied to this powered operand now gives index i after the second copy of $A_i$.

Every successful calculation is conditional on the recorded comparisons. The code uses `False` for one copy, `True` for long. In `pair`, `None` is a proved numeral. In the comparison oracle, unknown values cannot license a branch. Unsupported cases, fuel exhaustion and unproved cycles stop the search with `Outside`.

## Learning the conjecture and removing assumptions

Sample 21 unordered pairs with $50\le a\le b\le55$ from the even-count evaluator. Try successive moduli, requiring complete and consistent observations of the unordered residue pairs. The first fit is modulus three, with every pair accepted except $\{0,2\}$. This only **proposes** signs. For example, on independent indices the generated paths for the 18 combinations are as follows. Entries are half-indices of odd outputs, with the last one repeated forever.

| Residues of $(i,j)$ | One $A_j$ | Long $A_j$ power |
|---|---|---|
| $(0,0)$ | $i-3$ | $i-3$ |
| $(1,2)$ | $j-2,\ i-1$ | $j-1,\ i-1$ |
| Seven other pairs | $i-1$ | $i-1$ |

The entries are implications requiring the specific signs printed by the program. For instance the last line only needs $R(i-1,j)$. The middle line is interesting because **the first step can distinguish multiplicity and the second erases it**. Equalities of indices after substitution can only shorten these paths.

Here is the second search. Set $j=i$. Choose a boundary gap, here three. Try subsets of the three upper residues in order of increasing cardinality. Assume the proposed signs only at this gap on these residues. Derive signs at gap two, then gap one, then the neighbour trajectory. A comparison at an inner gap is licensed only at an earlier upper index or at the present index with a gap already proved. Reflexivity follows from the diagonal. For every other query **split the proof**, rerunning from the start with each Boolean answer and requiring both branches to succeed. A repeated query within a branch gets the same answer.

The first successful choice is $\{0,2\}$. These are the eleven leaves, grouped by the two case splits. Let $R_d(i)=R(i-d,i)$.

| $i\bmod 3$ | $R_2(i)$ | Unlicensed comparison split both ways for $R_2$ | $R_1(i)$ | Stable odd index |
|---|---|---|---|---|
| 0 | true | none | false | $i-3$ |
| 1 | true | $R_3(i)$ | true | $i-1$ |
| 2 | false | $R_3(i-1)$ | true | $i-1$ |

To check one leaf by hand take $i=1\bmod 3$, $R_3(i)$ false. Both $R(i-3,i-1)$ and $\neg R(i-2,i-1)$ hold by earlier rows. In $B_{i-2} B_i$ the two odd factors have indices $i-1$ and $i-3$. The former follows from $R(i-1,i-3)$ and the latter from $\neg R_3(i)$. They match. In $B_i B_{i-2}$ the second index is $i-1$. To compute the first, $B_{i-2} A_{i-1}$ uses $R(i-3,i-1)$ and gives index $i-3$. Again they match. The other branch changes the argument, yet still proves $R_2(i)$.

Start the induction at $i=12$, with all smaller neighbour trajectories and the inner gaps at positive indices checked by `test_base`. The greatest backward shift in the generated proofs is seven. All boundary calls have upper index at least seven. At step i the earlier trajectories imply all three laws of note 241 through height $2i+1$, since they only need neighbours up to $i-1$. Every use of `step`, `pair` and `even` stays within these levels. Each of the eleven leaves needs only one iteration to reach its fixed index, including nested orbit proofs. Thus the induction is well founded. The test replays the split signs, bounds and output paths. This is a computer-assisted argument with a handwritten justification of the proof rules.

## Checks and limitations

Run from the repository root.

```sh
python3 stabilize42.py
python3 -m unittest test_feedback42 test_feedback_table test_band42 test_direct38 test_stabilize42
```

For the independent-index experiment, recheck every premise with the [set-valued evaluator](../feedback42.py) on $1\le i,j\le180$, then compare every predicted step, its fixed successor, and the long-power answer. Of 64,800 possible instances per parity, 60,061 even and 60,072 odd satisfied the premises. Every one agreed. The remaining cases are outside these conditional proofs. These counts include the training region. The sampled periodic rule has no role as an axiom in the finite evaluator.

The search for a smaller boundary may fail because its proof language is restrictive. It cannot certify minimality or unbounded truth of the boundary. [The alternative two-height criterion](243-algebra.md) and [the recovery obstruction](245-direct.md) also remain available if the stronger stabilization law fails.
