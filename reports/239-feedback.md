# Row 38. A normal form for every input and a numericality question that survives

**Rank 307089819** is now the first open strict program at 42 bits. Its BLC is `000100010110110100000010110110010111010110`. Let $M=C_n=\lambda f x.f^{[n]}x$, with brackets denoting composition powers. Its β-simplification on M is

$$
X_0=M,\qquad X_{i+1}b=(b X_i)((X_i b) X_i),\qquad
P(M)=(X_n M)((M X_n)M).
$$

The [earlier bound](181-race.md) was conditional on the output being a numeral. Here we prove that the output **always has a full β-normal form**. Whether that normal form is always literally a Church numeral, with no η rule, remains open. A separate finite proof establishes numericality for $0\le n\le1024$.

## How to evaluate a pair without building the powers

The [checker](../feedback42.py) verifies the source equation and reads the answers at zero and one by direct graph reduction. They are zero and one. Fix $n\ge2$ for the proof. Use a block of height zero for a numeral $C_p$ with $p\ge n$. A positive block $(i,p)$ denotes $X_i^{[p]}$, with $p=1$ or $p\ge n$. For the parity refinement below also require every long count, including numerical indices, to have the parity of n. A single block of positive height means $p=1$.

**Application always gives another block with a long count. Any operator of positive height lowers the maximum of the two heights strictly.** Induct on the sorted heights, largest first.

1. Numeral action is arithmetic. $C_p C_q=C_{q^p}$ and $C_p X_j^{[q]}=X_j^{[pq]}$ for $j>0$. Both preserve the count conditions.
2. For a single operator of height $i>0$ on B of height j set $Y=X_{i-1}$, and calculate $U=B Y$, $V=Y B$, $W=V Y$, then $U W$. The calls for U and V have a smaller sorted pair. If $i>j$, all remaining heights are below i. If $j\ge i$, then U is strictly below j, since B has positive height. Also V is strictly below j unless $i=1$. In that exceptional case V has height j but acts on height zero, a smaller pair, giving W strictly below j. In all cases the last call uses two heights below the original maximum.
3. For a power, repeat the single action. If $i>j$ use the single-operator argument just proved on each smaller right operand, all of height below i. Equivalently prove the single case first for **every** $j<i$ at a fixed i, using only smaller maxima. If $i\le j$ the first result drops below j. Further single actions are either covered by smaller maxima or the earlier $j<i$ stage at this height. This staging avoids assuming a smaller right height at every iteration.

Thus the entire application tree is convertible to a finite block. A positive block has a normal form with one outer lambda. To see it, apply a single $X_i$ to a fresh variable f. Its head is f. Its two arguments normalize by induction on i since $X_{i-1} f$ is either neutral (a free variable applied to normalizable arguments) or $\lambda z.f^{[n]}z$ at level zero. The same proof works with any neutral normal form in place of f. Therefore composition powers normalize under their binder as well. This establishes existence of a normal form for arbitrary application trees over M and towers of any finite height. The result says nothing about termination of every reduction sequence.

## A Boolean law hiding in the height

Write $a,b$ for the height parities of two blocks and $a\star b$ for the output parity. Then

$$a\star b=(1-a)b.$$

A numeral preserves height. For an odd operator, the child Y has even height. Both $B Y$ and $(Y B)Y$ have even height by the smaller calls. The answer is even. For an even positive operator the child is odd, so $B Y$ has parity $1-b$, $Y B$ is even and $(Y B)Y$ is odd. The final result has parity b. Repeating either action preserves the formula. Thus every intermediate even height acts on this bit just like a numeral. The final answer in row 38 necessarily has even height. It is the distinction between **zero and positive even** that the bit loses.

## A finite proof with an infinite set of base numerals

There is a second, independent parity bit. The count in each block is either one or long, and **every long count has the parity of n**. Multiplication and positive exponentiation preserve this property. It changes what we can conclude from a cycle of even length.

At entry heights i and j, require $n\ge\max(2,i,j)$. The application theorem preserves this side condition. Return a set of possible heights, always with long counts. For a single action take unions at the four calls above. For a long action start with the actual operand height and its count flag. Apply one copy to every possible height, taking the union and setting the flag to long. Record the entire set and flag at every step until a state repeats. Such a repetition must occur because the height bound is finite. The transition on sets is deterministic even when individual results are uncertain.

For an orbit with preperiod r and period l, include a state before r only if its position is at least $\max(2,i,j)$ and has the required parity. A position on the cycle recurs arbitrarily late. Retain every cycle position when l is odd, and just positions of the required parity when l is even. These are overapproximations because we use a lower bound for n. The concrete computation at its actual count belongs to the resulting union.

The test is stronger than running the program separately at the first thousand inputs. For each fixed $1\le i\le1024$, on **all** $n\ge\max(2,i)$, $X_i$ maps every allowed numerical block to another such numeral. The archived calculation of this assertion gave the following results.

| Count information | Heights checked | First inconclusive height | Cached calls |
|---|---:|---|---:|
| Long, parity forgotten | 130 | 130, possibilities 0 and 128 | 62,403 |
| Long, even | 1,024 | none | 3,488,934 |
| Long, odd | 1,024 | none | 3,490,070 |

The first line exhibits a loss of precision, with **no counterexample**. For $i=n$ within the checked range the two other lines prove that $X_n M$ and $X_n^{[n]}M$ are numerals, so their application is numerical too. At higher inputs the normalization and parity theorems still apply. The unresolved step is a uniform proof of this numerical column or an actual failure. The [strict ledger](../results/strict42-next.csv) therefore keeps row 38 open.

Run `python3 feedback42.py --limit 1024` for the larger calculation and `python3 -m unittest test_feedback42` for the short regression tests. This is a computer-assisted proof with a handwritten argument for the algorithm.
