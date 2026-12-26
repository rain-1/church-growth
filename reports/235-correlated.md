# When the proof forgets a value, remember which copies are equal

The first two undecided 42-bit programs in [the previous ledger](../results/strict42.csv) both compute $p\,p$. An intermediate call in the second program has two possible heights according to our best bound. Independently guessing the height of each copy creates an apparent counterexample. There is only **one** choice to make.

| Row | BLC | $p$ |
|---:|---|---|
| 20 | `000100011010010110010110000001101101000110` | $(M X_n)(K M)$ |
| 21 | `000100011010010101011000000110110101000110` | $(X_n M)(K M)$ |

Here $M=C_n=\lambda f x.f^{[n]}x$, $K a b=a$, $I a=a$, $Z=K I$, $R a b=b a$, $X_0=M$, $X_{i+1}=R X_i$. Brackets denote composition powers. **Both programs return literal Church numerals for every natural n.** We use full β-normalization up to α-renaming, without η. The [interpreter](../correlated42.py) checks zero and one on the original source by graph reduction. The remainder is an induction for $n\ge2$.

## The language

The compiler reads application trees over M, I, Z, $K M$ and a tower $X_h$, with a single choice of h among $n,n^2,n^n$ throughout one tree. The choice is determined by the multiset of numerical clocks around R. A block $(i,k)$ denotes $X_i^{[k]}$ at positive height or the numeral $C_k$ at height zero. No block has count zero. At a positive height the composition power is a function, with a single copy denoting the function itself.

* A numeral on another numeral raises the right index to the left index. On a positive block it multiplies the count. It fixes I, Z and $K M$.
* One copy of $X_i$ for $i>0$ appends $X_{i-1}$ to its operand. Iterate this action k times. I passes through its operand, Z returns I and $K M$ returns M.
* A leaf gives a singleton set of answers. At an application, compute all pairs of possibilities. **If the two compiled subtrees coincide, take only diagonal pairs.** Every answer set covers the actual value at each input. Whichever representation covers that value can represent both copies. Structural induction therefore proves the rule, even when distinct representations might overlap. A failed operation anywhere on a required pair aborts the proof.

Only Z and height-zero blocks certify the final value. This treatment keeps β-convertibility of the copies separate from equality of abstract values. Two unrelated calculations sharing a height label would not warrant a common choice.

## The finite check

The [moving-height induction](203-reversal.md) supplies the operation on blocks. Use exact counts below 12 and otherwise the tag $12+(k\bmod12)$. Products and positive powers respect these tags. For large composition counts the checker requires a repeated state with preperiod at most 12 and period dividing 12. It unfolds the positive operator by appending its single child. After the first call each subsequent append still uses that child. The proof decreases the sorted pair of initial heights, with a positive block lowering the maximum when it acts. Numeral calls are direct arithmetic.

The input classes are individual $2,\ldots,23$ and the progressions $n_0+12s$ for $24\le n_0<36$. A moving height is $i+3t$. Use exact small heights for n, for $n^2$ below input six and for $n^n$ below input four. Otherwise use the progression from $n_0$ for the linear case, or from $30+(h\bmod3)$ for the other two. The actual heights belong to these progressions, since the base and exponent residues determining the latter powers are fixed. Every moving quantity in a calculation uses the same t.

The [table engine](../reversal_table.py) proposes constant or moving output from concrete cases three heights apart. It then checks a full successor step by unfolding the actual application and recursively requiring every auxiliary row. The largest moving index is translated to 24, 25 or 26 for reuse, with explicit checks of any earlier instances. The finite agenda has to close. Merely agreeing on two test inputs never certifies a row.

## The undecided branch inside a decided program

For $n\equiv8\bmod12$ let $H=n^n$. In the symbolic part of this branch tag 20 represents n and tag 16 represents a **strong** count $e\ge H$, $e\equiv4\bmod12$. The special rules of [the reset proof](204-reset.md) prohibit inferring this lower bound from multiplying two ordinary n counts on a positive block. Heights used in the proof never exceed H. The reset proof gives, for $i\equiv1\bmod3$ and $k\ge\max(i,2)$,

$$X_i^{[k]}M\quad\text{is a strong numeral or a strong power at height }i-1.$$

A first call on $K M$ uses up one copy to reach M. The code checks the remaining budget. It uses n only for the linear clock with $i\le n$ (or $i\le n-1$ on $K M$), and a strong count only directly on M.

For row 21 at $n=32+12s$,

$$p=X_{n-1}^{[n]}(K M)=X_{n-1}^{[n-1]}M.$$

The possibilities are a strong numeral and a strong block at $d=n-2$, a positive multiple of three. Both diagonal calls are numerical by the checked table. The mixed call of the numeral on the block retains height d. This impossible combination is precisely what defeats the independent calculation.

| 42-bit row | 20 | 21 | 263 | 264 | 268 |
|---|---:|---:|---:|---:|---:|
| Verified moving rows across input classes | 330 | 333 | 324 | 331 | 334 |
| Used the two-way answer | no | yes | no | no | no |

These counts include auxiliary reset obligations. This method also decides 18 and 33 open programs at 43 and 44 bits. It does not determine the exact intermediate height on the exceptional progression, or give a general solution for unrelated moving clocks. Run `python3 -m unittest test_census42_next.Applications.test_correlated` to check the counts, the two branches and the false mixed answer. The induction is handwritten.
