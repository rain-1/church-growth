# A loop can change every argument it consumes

Take a closed transformer P and define

    L x y = x x (P y).

For every term u, L L u has **no weak head normal form**. Two head contractions give L L (P u). Inductively the same two steps apply with P^[k] u in the last slot. The head never demands that slot, even though it removes it from the stack and builds a new argument from it. P need not terminate. With P=K the successive arguments gain an unused binder at every turn. A test requiring equality of the operands consumed during the loop misses that example.

The important question is whether a piece of syntax has to be *inspected*, even if it is popped, substituted, or copied many times. [forget44.py](../forget44.py) turns this distinction into an automatic test.

## The machine and the claim

Run a call-by-name machine on F Cₙ, maintaining the current term, an argument stack with the next argument first, and the number of opened output binders. Peel applications onto the stack. A lambda consumes an argument, or if the stack is empty opens one of the two expected binders with a fresh rigid symbol f or z. With two binders open, f must have exactly one argument and the machine continues on it. The only success is z without arguments. Any exposed incompatible shape rules out a Church numeral under full β-normalization without η.

If this deterministic reader runs forever, F Cₙ cannot have a Church numeral as its normal form. Indeed normal order would reach both abstractions of a numeral and read its finite chain of applications. This conclusion allows an infinite branch **under** a lambda. It establishes weak head divergence only when the head reduction itself loops before exposing an unapplied abstraction.

## A finite invariant

Choose two visited states separated by p>0 moves, with the same binder count and no loss of stack height. Form their common syntax by keeping equal subtrees, descending through corresponding applications and abstractions, and replacing any other mismatch by a hole. Each hole can denote any well-scoped term. There is no requirement that two holes have equal fillings.

Use that pattern as an induction hypothesis. Execute p moves symbolically. A hole can be substituted into a body or moved to the stack. Stop the attempt if execution has to inspect a hole. Under a binder, substitution into an unknown subtree leaves a hole, because the substituted result is still some well-scoped subtree. The visible de Bruijn indices are substituted normally. The operands supplied at the root are closed apart from the two rigid names.

There are two stack cases.

* At unchanged height require the exact stack length, so emptiness and arity tests are meaningful.
* At increased height keep only the original number of arguments and allow any suffix. During replay every contraction must use a known stack slot after pushing visible applications. Forbid a rigid arity test or opening an output binder with a possibly hidden suffix.

At the end require the same binder count and the observed stack height change. Take the common pattern of the initial guess and the visible part of the resulting state. If it loses information, try that weaker guess again from the start. Only an unchanged guess is a proof.

**Soundness.** One symbolic move covers every concrete move from an instance of the pattern. This follows by the substitution observation and the checks on stack access. Induction over p moves therefore puts every instance back in the same pattern when the final containment check passes. The original state is an instance. Induction over the number of periods gives an infinite run. This proof also explains why merging the two initially observed states alone would be insufficient.

## A 41-bit example from the search

    00010101011000000101101100001101010001010
    F M = M (λa b.b a D) M I M
    D a = a a          I a = a

At n=3 let X₀=M and Xᵢ₊₁ b=b Xᵢ D. Then

    X₃ I M →* X₂ D M →* X₁ X₁ D M
           →* X₁ M D D M →* M M D D D M.

Here M M=C₂₇. The first two D arguments force D^[27] D in operator position. The one-step loop D D and induction on the number of surrounding D applications give weak head divergence, as in [the earlier example](93-next-input.md). This hand calculation is a check on the automatic rejection.

The first wildcard pass rejected 952 distinct reducts. Another two were rejected by applying the same test to a representative before simplification. These are counts of failed strict numeral tests. The code need not distinguish a loop under a binder from an ordinary head loop. It looks at bounded histories and bounded patterns. No answer is inferred from exhausting those limits.

Run `python3 -m unittest test_round5.Examples.test_growing_operand` to compare the growing example with the older stack test. Run `python3 round5.py` to replay all saved search decisions without timers.
