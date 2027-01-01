# 673. A huge numeral can be harmless if it cannot set the clock

[Prover](../word_budget33.py) · [Tests](../test_seeds673.py) · [Source list](../results/size670/rivals.csv) · [Earlier height bound](657-readout.md)

Supply $M=C_n=\lambda f z.f^{[n]}z$ to a closed BLC program. Measure the unshared BLC bit size of its full normal-order β-normal form, without η. Allow finitely many missing answers. Write $F_0(x)=x+1$, $F_{r+1}(x)=F_r^{[x]}(x)$ and $A(n)=F_n(n)$.

The new rule covers **69 of the 79** possible rivals to the larger of [P](666-champions.md) and [J](655-witnesses.md) at a 32-bit budget. Each successful program falls below $A(n^n)$ eventually. In particular it loses to both P on large even inputs and J on large odd inputs, since $n^n<A(n)$ eventually and both winners of those two-way comparisons exceed $A(A(n))$ on the relevant progression.

## The fixed-clock theorem

If `word_budget33.bounded_size(t)` returns a family, the answer exists for $n\ge2$ and has size eventually below $A(p(n))$ for some polynomial p depending only on the source. A shell success even gives a primitive recursive bound.

The [old word calculus](285-word-budget.md) treats three data families separately. A shell is a numeral or identity with counters for unused binders. Right-operand and marked words are compositions of instructions carrying lower words as parameters. A word's height is the maximum nesting of its instructions and their payloads. Application can create immense lists yet never raises the maximum height of the two operands. Neutral letters are available during [full readout](657-readout.md).

Here are the changes in the proof search.

1. Reserve N for the external numeral M. In particular $M M$ is now ordinary data W. Its value $C_{n^n}$ is legal, but that numeral cannot act as an external repetition count. A right-operand word applied to M also returns W, even when it must be a numeral.
2. Allow W to act only on W. Do not pass in a map whose execution might add new instruction levels. Repeat a suspended operator on **data** with W as the only loop invariant. As before we may first do up to two steps to enter W, or certify the last two steps independently of the prefix. In the latter test an unknown seed has no usable data properties.
3. Keep exact lambda closures, constants, identity and suspended powers. M on a constant or identity preserves it. M on a suspended power multiplies its multiplicity by n. A new suspension starts with multiplicity n. Thus every outer loop that actually needs a count uses $n^d$ for fixed d, apart from removing a bounded prefix. On exit its state is ordinary W, so it cannot retain a multiplicity as a new control parameter. Use the same direct full readout as in 657.

To see why d stays fixed, follow the finite derivation. A closure remembers its syntax and the abstract values of its free variables. Only M can install a new exponent factor. A successful body check under the generic W assumption is repeated with **only W** at the loop boundary. The syntax of the captured operator remains unchanged, and the same finite step proof serves every time. Thus the number of M applications that can stack up on one suspended operator is bounded by the fixed proof, even for nested loops. The two-step tests also have fixed derivations. Exact lambda calls that erase a parameter require no certificate on its value. Every successful closed word or suspension used in local binder elimination exposes an abstraction, as in 657, so the simplifications preserve the β-normal form.

Count one outer operation per word application, composition, readout, explicit constructor or elementary bookkeeping action. All scans internal to a word operation will be paid for separately. The finite proof now unrolls to a polynomial number of outer operations. Fixed branches add their counts, and each loop multiplies its body bound by a fixed power of n. A fresh instruction raises the largest available height by at most a fixed constant for its template. Word application and composition preserve that upper bound. Repeating an entire data word copies its list without stacking new instructions. Starting from M therefore gives a polynomial bound $h(n)$ on **all heights**, even when the sizes stored at those heights are already beyond primitive recursion.

At fixed maximum height h, the [word evaluation induction](285-word-budget.md#charging-for-data-operations) with the [extra readout steps](657-readout.md) bounds one operation on data of size x by $F_{c(h+2)^2}(x)$ for a fixed sufficiently large c on a uniform tail. This covers each scan, including copies and binder readout. The constant may depend on the finitely many templates used. Choose a polynomial p exceeding the starting data size, outer operation count, and $c(h(n)+2)^2+1$ with slack. A single successor row at argument $p(n)$ can pay for that many calls to the operation bound. Increasing p by one if necessary gives the strict inequality with $F_{p(n)}(p(n))$. In the shell case all individual operations, including readout, are primitive recursive independently of the counters, so ordinary primitive recursion suffices throughout.

This result does not give a linear bound on p. For instance, for 31.25 put $V m a=m(m a)m$, $U=V M$. Then $V V M=U(U V)U$ and $U a=a^{[n^2]}M$. Building $U V$ may use a fresh instruction on each of $n^2$ steps. The rule only needs polynomial height.

## The first 25 at exactly 32 bits

Number the [rivals](../results/size670/rivals.csv) from one independently within each length. All the first 25 original 32-bit sources succeed, without first simplifying. The prover uses the following distribution.

| Family | Rows |
|---|---|
| Shell | 6, 8, 9, 11, 17, 22, 24, 25 |
| Right operand | 13, 21 |
| Marked | 1–5, 7, 10, 12, 14–16, 18–20, 23 |

Here are some stronger bounds and direct checks. Write $K a b=a$, $I a=a$, $D a=a a$, $R a b=b a$, $T a=a(K a)$. All these steps use exact β conversion. In addition to the shell rows, **every marked row in the table except 12 and 14 has a primitive recursive ceiling**.

* **1–4.** There are $n^2$ steps followed by an outer M. Squaring from $K(K M)$ strips the two constants and then squares numerals. Repeated M operands from K give $K M$, M, then numeral arithmetic. T swaps $K M$ and M. The update $a\mapsto a(K(K a))$ cycles from M through $K(K M)$ and $K M$ back to M. The outer M fixes constants and exponentiates numerals.
* **5 and 23.** Put $B b=b(b M)$. This is a fixed-height marked letter. In 5 the answer is $V(K V)$ with $V=M B$. The unexpanded expression uses only a fixed number of height levels. In 23 the identity receives n copies of B as successive arguments, again never raising the maximum height. A fixed height gives a fixed finite-row bound per operation.
* **7, 10, 15.** Row 7 supplies $n^2$ copies of M to $M K$. The first produces n unused binders around M, then the operands peel these and exponentiate. In 10 each update from K effectively supplies one M, since the partial answers are abstractions. In 15 each update squares the current abstraction starting at $K M$. The first gives M and further squares are numeral arithmetic.
* **16, 18–20.** In 16 the update $X'b c=b X$ on final $K M$ gives $K M$. In 18 the body $b(b X)$ gives M there. In 19 the tower $R^{[n^2]}M$ on $K M$ returns M immediately. In 20 the T orbit from M alternates M and $K M$ and the final argument is $K M$.

In **12 and 13**, the update starts at $K M$ and immediately returns M. Each subsequent update supplies the old value X with a new command $\lambda b.b(b X)$ or $\lambda b.b X b$. The first command is marked, the second is a right-operand instruction. In **14** the command is $R X$, and there are $n^2$ steps. In **21** the next right-operand command is $\lambda b.b(X X)b$. The self-pair costs no extra height. Thus all four more complicated bounds follow by allowing the height to grow with the number of updates.

## Checks and boundaries

Run `python3 -B -m unittest test_seeds673`. The finite checks replay the original sources, exercise an infinite syntactic family at seven clock depths and check refusal on J. They also show a useful false negative at 32.40, where a map is iterated to produce $T^{[n^n]}$. The simple T orbit happens to keep this cheap, but the new rule declines to handle the map. A refusal gives no growth or domain conclusion. The polynomial-height argument and the individual improvements are handwritten.
