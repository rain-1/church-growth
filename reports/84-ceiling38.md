# Four escapes from the level bound, one way back

**The 37-bit feedback champion survives 38 bits.** The domain is closed programs that return a Church numeral on every Church input, including zero. Normalize fully by β without η and take the largest unshared size so far. Since Cₓ costs 5x+6 bits we compare indices.

    0100011001101000000101011011001101010
    (λb.b (b b)) V       V t a = a t (a a) a

This is an eventual result. The proof allows arbitrarily large finite exceptions. In particular the 38-bit C35 ignores the input and returns C indexed by 2^256. With B x=x (x C₂), B B=B (B C₂)=B C₁₆ gives that value. C382 applies a fixed huge numeral to the input, giving n raised to the power 2^65536. Neither can keep up indefinitely.

## What we have to beat

Take A₀(y)=y² and Aᵢ₊₁(y)=Aᵢ iterated y times from y, y≥2. [Note 66](66-feedback.md) proves that two rounds of V already beat A_{p(n)}(n) eventually for **every primitive recursive p**, and proves the order of the three feedback programs. At 38 bits it suffices to put all new programs below some such bound. Replacing p by its running maximum keeps it primitive recursive. Finitely many early outputs are eventually absorbed too.

The audit in [growth38.py](../growth38.py) covers all 4,383,517 successes in [the census](83-census38.md). Ordinary size profiles and numerical expressions use fixed nests of arithmetic operations, branch tests and numerical iterations, as in [note 53](53-ceiling.md). The [bounds ledger](../results/38/bounds.csv) lists **all 2,271 exceptions** to this extraction. Here is how their proofs control growth.

* 857 initial proofs consist of 502 reductions, 191 direct and 164 cycle proofs. These and the finite power, word, observation, transport, identity and erasure arguments use fixed arithmetic loops. In a finite cycle proof restore integer slots for all suppressed counts in the entry shape. Each pass has a finite derivation using the same slots on exit. Iterating this integer update is primitive recursive. Sharing can be expanded to finitely many slots at each boundary. The abstract calculation alone does not bound the integers by the number of states.
* In 723 cases the restricted carrier interpreter of [note 66](66-feedback.md) succeeds. Its restriction matters only when an iteration can **change a stored map**. It bounds those counters by a fixed power of n^n. A map may be called a much larger number of times when it stays fixed. Four more cases require the calculation below.
* For the rank, level, memory, list and probe arguments in [notes 81](81-squares.md) and [83](83-census38.md), store exact repetition counts, list lengths, phases and indices. A finite sequence of calls to a lower routine, or a loop bounded by a stored integer with a fixed routine, costs at most a constant number of additional A levels. Indeed for a current bound z large enough to contain the data, one such loop of at most z calls to Aᵣ fits in Aᵣ₊₁(z). A fixed amount of arithmetic or coding can use a fixed extra number of levels. A loop count computed first can be included by increasing z before the loop. What must be bounded independently of these integers is how often we **replace the routine**.
* In the level table at maximum h, first compute the action of a top block on lower arguments. This uses only earlier levels. Its arbitrary powers require one loop. Then fill the opposite column in increasing left level, one fixed derivation and a loop per entry. At most quadratically many stages in the original height suffice. The same accounting uses the ordered pairs of [note 51](51-depth.md) for right ranks and one or a fixed number of additional loops per constructor for the self-pair and memory rules. In C350 the even branch adds one list level per update. The odd branch returns to a number in three updates. C285 has only n reversal levels. The stack and fixed-probe reductions need no larger height. All these initial heights and update counts come from fixed numerical trees or products on n, including n², n^n and (n^n)^n. They are primitive recursive. Thus even when a lower routine is called a non-primitive-recursive number of times, the level bound is primitive recursive.

## The four remaining carrier cases

G541, G622, G806 and G970 use

    F a = a (λb.b a a).

Their outer clocks are only n or n^n. The problem for the automatic bound is the **inner** clock a, which can depend on previous answers. For X=Cₓ, x≥2, put J b=b X X. Then F X=W=J^[x]. On numeral y, J gives x^(x^y). To compute F W put B b=b W W. Then

    F W = J^[x] B
    J B = B X X = X W W X = J^[x²] W X
    J W = W X X = (J^[x] X) X.

In particular we are back at a numeral after two updates. Reading the last two lines inside out gives x+(x²−1)+(x−1) double powers and two single powers, hence a tower of **2x²+4x−2** base-x exponentiations from x. This recovers [the earlier two-step law](76-lists.md) for four different consumers. Iterate that numerical update in pairs. A leftover W acts on numerals by a fixed numerical loop. The seeds are M or M M, and the consumers apply to M, supply another M or repeat the fixed result n times from M. All four therefore have primitive recursive tails. This completes the upper bound, so the top three through 37 remain the top three.

## What remains to order

Of the new programs **4,377,668** inherit a record from [the previous atlas](75-atlas37.md) by identical nonconstant descriptors, identical constant peaks or [a shared β-reduct](../results/38/equal.csv). The [growth file](../results/38/growth.csv.gz) uses the 37-bit record IDs. [5,849 programs](../results/38/frontier.csv) still need placement, consisting of 4,030 expressions, 549 profiles and 1,270 without either descriptor. These counts are programs, not distinct new laws. No strict-numeral question remains among them.

Constant tails need special handling. [888 early peaks](../results/38/exceptions.csv) exceeded the tail maximum. The prefix routine also declined eleven cases, listed in the publishing code. For the first three the peak is one. In order, repeatedly supplying E to K M reaches M then E, iterating a ↦ a (λb.a (λz.b z)) from I reaches E and stays there, and iterating X ↦ λb.X (λz.b z) from I does the same. At zero and one check directly. In the next seven, under the f binder the probe I stays I under numerical powers, composition and application of the numerical maps a ↦ M a and a ↦ a M at numerical seeds. In the last of these seven, appending M repeatedly from Z passes through I then M, and the final I suffices. These seven peaks are zero. The eleventh is C69, C₂ D C₂ with D x=x x, constantly indexed by 256.

Run the commands in [note 83](83-census38.md). This is a mathematical ceiling proof with an executable case split. It does not assert an exact order within the frontier or cover programs that fail the all-input numeral condition.
