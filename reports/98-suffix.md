# Throw away the first million steps

The first expression on the [previous list](https://github.com/rain-1/church-growth/blob/d6fd311/results/remaining44.csv) has an enormous computation under a binder.

    00000101010111011000000110110011010000010
    F M = λf.(M M) R (f f) Z
    R a b = b a          Z = λa b.b

Use full β-normalization without η and M=Cₙ. **F M is exactly zero for every n≥0.** At positive n, M M iterates R a total of nⁿ times. At zero, M M is I, so there is still one R. In either case the expression under the binder is R u Z for some u. It reduces to Z u=I. The outer λf.I is C₀. We never need to know what u is.

More generally if a function S satisfies S u v=w for every u, then S^[h] x v=w for every h≥1. Even the normalizability of x is irrelevant. We used this fact to design a procedure for discovering how many steps we can forget without knowing in advance what observation will be made at the end.

## From an observation to an automatic rule

Fix b≥4. Suppose a count k is known only to be at least b, perhaps with a known residue. For any term A and initial state x we have

    A^[k] x = A^[b] (A^[k−b] x).

Replace the parenthesized prefix by a symbol Ω? standing for **any term**, including one with no normal form. Evaluate the remaining b applications. The symbol is an unknown, not a specific divergent expression. No computation is required to produce it.

[dag38.py](../dag38.py) implements this as observation mode 3. Here are the obligations in addition to the [finite numeral calculus](95-folding.md).

* An unknown in function position gives an unknown. A known constant function can discard an unknown argument. An abstraction can capture it, but no fact about its shape is added.
* A fresh letter applied to an unknown cannot tell us whether we have a word. Return unknown in this case too. Without this guard an unknown operand could be mistaken for a definite failure.
* In the two-binder test, an unknown after either application is inconclusive. An exposed rigid head before the second binder, a definite abstraction after both, or a rigid head of the wrong shape can exclude a numeral. An exact rigid word ending in the second variable certifies one.
* An internal probe can replace a closure by a numeral only when the two-binder test with fresh names certifies that result. The separate identity check and the guarded simplification of λx.E x require the same abstraction guarantees as before.

To justify the rule, interpret an abstract value as a set of possible terms, including all terms for the unknown. For a closure the body is fixed and its captured arguments range over their respective sets. Induct on the successful finite calculation. The added iteration rule is valid because the discarded prefix belongs to the unrestricted set. Each subsequent application respects inclusion by the induction hypothesis. Substitution and copying need no correlation between different occurrences of the unknown. Forgetting that correlation can only weaken the information. The ordinary rules deal with exact counts and numerical arithmetic. The final shape tests accept or reject only when the conclusion holds for every member. This lets the same argument work under a binder, inside nested iterations and with unevaluated operands.

The [search](../frontier44.py) tries cutoffs 4, 6 and 8. For positive proofs it requires both parity classes above the cutoff and all smaller exact inputs. Negative proofs need only a single input. A failure to establish the observation leaves the case unresolved. For example iterating self-application on a positive numeral keeps producing numerals, but iterating it on an unrestricted unknown gives no such guarantee.

## How many lambdas can survive?

The same principle found this 41-bit counterexample.

    00010101010101010110101010100000110101010
    G M = Q K M M M
    Q = ((((M M) M) M) M)
    K a b = a

For n≥2 the index q of Q is obtained from n by replacing a with nᵃ four times. Thus q≥6. The result is K^[q−2] M. Two of the three M arguments consume wrappers. The first M supplied the seed. At least four unused binders survive, so this cannot be a numeral. All these terms normalize. At zero and one direct evaluation gives numerals, so the **first** failure is two. The search happened to record six. The difference illustrates why a witness column is not a first-failure function.

The proof needs less information than even that formula. Six copies of K applied to *anything*, followed by two operands, expose at least four binders before reaching the unknown. That alone settles the negative test.

## Census update

This extension of [the fifth search](97-frontier.md) settled 556 positive and 1,041 negative cases. Nine of the positive cases came from the separate 40-bit frontier. On the original 22,173 shared expressions it settled another 1,588. Across the two searches **10,917 distinct expressions are now decided**. There are 1,993 all-input numericality proofs and 8,924 rejections. The [11,256 remaining expressions](../results/remaining44.csv) start with 359 at 41 bits.

| Bits | Newly decided since the original scan in note 90 | Still open |
|---:|---:|---:|
| [39](../results/39/frontier.csv) | 4 | 29 |
| [40](../results/40/frontier.csv) | 18 | 144 |
| [41](../results/41/frontier.csv) | 719 | 644 |
| [42](../results/42/frontier.csv) | 1,065 | 1,320 |
| [43](../results/43/frontier.csv) | 3,601 | 3,158 |
| [44](../results/44/frontier.csv) | 7,191 | 6,890 |

Sizes 41 through 44 have **12,012 open programs** after resolving 12,576. The earlier sizes account for 22 additional program verdicts. The combined [proof ledger](../results/round5.csv) has 10,933 distinct rows because six of the earlier cases also occur among the shared expressions. This is a strict numericality census. It does not update the growth order.

Run `python3 round5.py` to replay all 10,933 rows without timers. Run `python3 -m unittest test_round5 test_census44 test_census40 test_continue40` for the controls, two examples above and ledger tests. To reproduce the combined discovery from the results at `d98943d` in a clean checkout, use the commands in [note 97](97-frontier.md#replay) with `suffix obstruction` appended after `early` in the search command. Exact counts can vary with CPU limits. The published arrays were checked against the previous census byte by byte. These checks complement the mathematical arguments and do not provide a formal verification of the full implementation.
