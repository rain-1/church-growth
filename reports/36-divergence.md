# Two infinite head reductions hidden by wrappers

The programs here occur in the [33–34-bit strict census](35-carriers.md). We prove divergence already under weak call-by-name evaluation, so no full β-normal form exists. Write →ₕ for head reduction with no descent under lambdas. Every displayed head computation remains valid with arbitrary trailing operands. We need no η rule.

## A growing chain of absorbers

The 33-bit `010001101000011000011100111000110` is D A, with

    D x = x x
    K a = λb.a
    T x = λa.x (x (K a))
    A x = x (T x).

Call X a peeler if whenever U →ₕ* K y, the term X U →ₕ* y. The operand K y here is the actual closure λb.y with y closed. A peels because it puts U at the head with one argument. If X peels, T X peels. Indeed (T X) U →ₕ X (X (K U)), whose operand reduces at the head to U and then K y. Use the peeler property again on the outside. A term reducing at the head to a peeler also peels.

There is a small syntactic detail. In the program T is written inline, so define X₀=A and Xⱼ₊₁=λa.Xⱼ (Xⱼ (K a)). This definition needs no reduction under a lambda.

For U reducing at the head to Xⱼ, the term A U advances to Xⱼ V where V=λa.U (U (K a)). To handle the suspended U in V, enlarge the classes inductively. Class zero contains all terms reducing at the head to A. Class j+1 contains terms reducing at the head to λa.W (W (K a)) with W in class j. Every member peels by the preceding argument.

For X in class j and Y in class l, X Y reaches A Y′ for some Y′ in class l. Induct on j. At a successor unfold once to W (W (K Y)). The new operand reduces to Y by peeling, and W belongs to the preceding class. Now A U with U in class j takes a positive number of head steps to U V with V in class j+1, hence to A U′ with U′ in class j+1. Starting from A A gives infinitely many head steps. Every Church input diverges.

## One input turns into an infinite head loop

For the 34-bit `0100011010000001011101001011011010` put

    B t a = t a (a t a)
    E = C₁
    Q = B E.

At input one the program reduces to Q (E B E). For every r we have Q r →ₕ* r (r E r) using the two operands of E. Say r represents Q if for every s we have r s →ₕ* Q s. This holds for E B E, which reduces to Q, and for Q itself.

If r represents Q then (r E r) s reaches Q E r s, then E (E E E) r s, then r s, hence Q s. Thus r E r represents Q too. Each Q r advances by positive head work to Q (r E r). This proves divergence at one. At zero the direct evaluator sees a numeral. We make no claim here about the rest of this program's domain.

These proofs justify the two structural rules in [higher.py](../higher.py). Run `python3 -m unittest test_extend` on goblin to check the certificate assignments. The infinite inductions themselves are for mathematical review.
