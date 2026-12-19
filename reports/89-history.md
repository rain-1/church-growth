# A list that contains its own history

39-bit case 319 builds a list of the preceding lists. Even a small input defeats direct expansion. The answer at every n≥2 is **zero**.

    000101011001100000011100110001110001010
    λn.n (n (λx b.x (b (K x)))) I n

Here K a b=a, I a=a and Z=K I=C₀. Normalize fully by β without η. Write M=Cₙ. Put

    X₀ = I
    Sᵢ = K Xᵢ
    Xᵢ₊₁ b = Xᵢ (b Sᵢ).

Our program returns X at height n² applied to M. More generally, for **every** height h≥3 and every positive numeral N the result Xₕ N is Z. At height one it is also Z. At height two it is X₁, a one-binder normal form, so this is a genuine exception for the independent clocks.

## Why the same suffix appears twice

Write Wⱼ for the string of arguments Sⱼ Sⱼ₋₁ … S₀, with W₋₁ empty. Then Xᵢ b=b Wᵢ₋₁. Thus Xₕ N=N Wₕ₋₁. A positive numeral preserves the constant function Sₕ₋₁. At h≥2, supplying the next argument exposes Xₕ₋₁ Wₕ₋₃. Define this shorter problem by

    Fᵢ = Xᵢ Wᵢ₋₂       (i≥1).

We have Xᵢ Sᵢ=Fᵢ for i≥1 because Sᵢ discards the first argument of Wᵢ₋₁. Now expand the first argument of Fᵢ for i≥3.

    Fᵢ = (Sᵢ₋₂ Wᵢ₋₁) Wᵢ₋₃
       = (Xᵢ₋₂ Sᵢ₋₂) Wᵢ₋₃ Wᵢ₋₃
       = Fᵢ₋₂ Wᵢ₋₃ Wᵢ₋₃.

One copy of the suffix comes from the history inside Xᵢ. The other was already waiting outside it.

Directly F₁=X₁, F₂=Z and F₃=X₁ S₀ S₀=Z. To prove Fᵢ=Z for i≥4, set j=i−3. We need Z Wⱼ Wⱼ=Z. At j=1, Z W₁=Z. For j≥2,

    Z Wⱼ = I Wⱼ₋₁ = Xⱼ₋₁ Wⱼ₋₃ = Fⱼ₋₁.

At j=2 this gives X₁ and X₁ W₂=X₂ S₁ S₀=I S₀=Z. At j≥3 the induction hypothesis gives Z, and the second copy gives Z again. This completes the induction. The [checker](../balance40.py) admits arbitrary products of numerical trees as heights once they are guaranteed ≥4, and arbitrary numerical trees as final operands. At inputs zero and one it uses independent reductions.

## The cost of the proof and the cost of the walk

Here is a precise separation for a particular evaluator. Start just after the positive numeral has exposed Fᵢ, where i=h−1. Use a stack of arguments S and charge one transition for each of the following rules. Stop at an empty stack.

    X₀ Sₐ  →  Sₐ
    Sⱼ Sₐ  →  Xⱼ
    Xⱼ Sₐ  →  Xₐ Wⱼ₋₂       for j≥1

The last rule expands the history and consumes its first element together. These are **list-machine transitions**. Individual β-contractions, materialization costs and the setup of the stack are excluded.

Let Cᵢ be this count from Fᵢ. Directly C₂,C₃,C₄,C₅ are 2,4,8,13. For i≥6, two applications of the third rule expose Fᵢ₋₂ and the two copies of Wᵢ₋₃. Reducing the first part costs Cᵢ₋₂ and leaves Z. Each copy takes three transitions to reach Fᵢ₋₄ from Z, then Cᵢ₋₄ more to return to Z. The pending suffix cannot affect the walk until the current arguments are exhausted. Thus

    Cᵢ = 8 + Cᵢ₋₂ + 2 Cᵢ₋₄.

Adding four to C gives a homogeneous recurrence with roots 2 and −1 on each parity. For k≥1 this yields

    C₂ₖ   = 3 · 2^k − 4
    C₂ₖ₊₁ = (25 · 2^(k−1) − (−1)^(k−1)) / 3 − 4.

For the actual program the list phase takes Θ(2^(n²/2)) transitions. At input 100 the count has **1,506 decimal digits**. Yet a single induction with fixed base cases settles the answer for every n≥2. This does not lower-bound other evaluators or the shortest proof. [history40.py](../history40.py) implements the direct stack and the formula independently. The tests compare through i=32 and check the recurrence through 999.

## Other cancellation rules in the same checker

The remaining families use n≥2. Exponents on K count wrappers, so Kᵈ b has d unused outer binders. A positive power of a constant function is the same constant. A discarded operand can be arbitrary, including a nonnormalizing term.

### Balanced transformations

Consider a transformer

    U a b = a (Kᵖ b) e₁ … e_q.

Each e can use a and b. Applying U iterated n times to a and then b supplies a with Kᵖⁿ b followed by qn operands. This follows by induction even though the operands can change. If a is n iterations of V, where V wraps d binders or appends −d arguments, the net balance is n(p+d−q). At zero balance every appended operand is erased. The result is b. The two forms of use are the identity applied to a numeral, and the identity under a spare binder, giving Z.

A second possibility is that a itself is n iterations of another transformer of the displayed shape with q′ outgoing operands. When q>0 one of the qn operands starts that transformer. The wrapped b now consumes its transformed first argument, q′n more operands and the remaining qn−1. Thus p=q+q′ suffices. For example 40-bit C52 uses p=2 and q=q′=1. The proof never inspects the argument that starts the second transformation.

With U a b=a b b, applying U^[n] to itself and then b gives b followed by 2n copies of b. This preserves I and Z since Z Z=I and I Z=Z. With U a b=a b I, applying U^[n] to itself and then to itself again eventually gives I, since the first I starts the next transformer and all remaining operands are I.

### Working under binders

* If U a b c=b E, any positive number of updates followed by Z returns λc.Z E=Z.
* For U a b c=a K c E, n updates from M give M K c followed by n operands. These erase the n wrappers and return c, giving Z under the two binders.
* For U a b c=a (λz.z E) (K c), n updates from M give M (λz.z E′) (Kⁿ c). Each application removes one wrapper. Again the result under both binders is Z. The variable z may occur in E′.
* In 40-bit C171 take U a b=a (K b). From M after n updates apply I a total of n times. The first gives M (Kⁿ I)=Kⁿ I. The rest leave K I=Z. In C213 use U a b=a b I from Kⁿ M. Applying the result to b gives Kⁿ M b followed by n copies of I, hence M I=I. Abstracting b gives Z.

### Reloading a stack

* The update x ↦ x (a K b E) with a,b each x or M takes M to Kⁿ⁻¹ M. Each remaining update removes one wrapper. Every multiple of n steps returns M. For 39-bit C204 the clock is n².
* C131 uses x ↦ x (λy.K² y) M. Starting at Z the first step yields M. The next loads K²ⁿ M and each subsequent step consumes two wrappers. The cycle from M has length n+1, which divides n raised to any positive even power minus one.
* Appending K to M gives the builder M K. A second K gives Kⁿ K. After n more arguments we are at K and each pair of further K arguments returns K. Every product of positive numerical trees on M has the parity of n. A product with two factors or a nonlinear factor is at least n+2. The checker then supplies two numerical operands to K. In the companion rule start at M K and append M repeatedly. At n+1 steps we have M and thereafter numericality is preserved.
* The update λx b.x (K x) b interchanges K M and M. Either result applied to a numeral is numerical. The update λx b.x (K x) x b fixes I. All identity simplifications here are β-reductions on explicit abstractions.

Run `python3 -m unittest test_continue40`. The history tests vary the two clocks independently and include height two. The [change ledgers](87-powers.md) identify all uses. These induction rules give sufficient conditions for the strict census. They do not classify arbitrary list constructors.
