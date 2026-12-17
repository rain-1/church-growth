# Proving only what a function will be asked

At exactly 35 bits, 5,977,863 closed programs split into **713,337** that always return Church numerals and **5,264,526** with a counterexample. We require full β-normalization without η on every Church input starting at zero. The first pass left 235 programs. The 33–34-bit rules decided 108 more. This note proves the positive rules for the last 127. See [the negative rules](43-six.md) and [case ledger](../results/35/resolutions.csv).

## Learning a finite invariant

An iterated constructor can keep building larger functions which the consumer will only ever call on I. Can we learn just this one result? Sometimes its proof needs a second observation, which in turn needs a third.

Fix n≥2. Write M=Cₙ, P=n^n, Z=C₀=K I, K a b=a, I a=a. In [probes.py](../probes.py) a table records some exact β-equations g t = v, with t and v drawn from

    I, Z, M, Cₚ, K M, K (K M), K Z.

A blank makes no assertion. Compute the seed table, advance twice through the constructor and call the resulting table B. Recompute the next table using only B as information about the previous function. Delete any entry of B that this step fails to reproduce. Repeat until no deletion occurs. At most seven strict weakenings are possible.

**Proof.** Every remaining equation holds at step two since we only deleted entries. The final check proves they jointly imply themselves one step later. Thus the table is valid for any count at least two. Apply the actual consumer to it. This proves 34 all-input results after checking zero and one separately.

The interpreter uses β-substitution, exact constants, and positive numeral application. It can forget the exact index of a numeral while retaining the lower bound two. Applying a numeral to I, Z or a constant leaves that function. Applied to a map it forms a power. A power of a power still repeats at least twice. The abstract evaluator may substitute the result after two updates when one further update preserves that abstract result, by the same induction. Losing information cannot create a positive assertion. A resource limit or missing observation simply fails the attempt. The class includes arbitrary larger numeral clocks and is independent of the 35-bit budget.

## Two interacting arguments

O84 iterates a ↦ a (λb.b a b) from I and applies the result to M. Set X₀=I and Xᵢ₊₁ b=b Xᵢ b. The useful invariant has **two independent indices**.

    Xᵢ Xⱼ = Xⱼ.

Induct on their sum. The left identity is immediate and Xᵢ₊₁ I = Xᵢ I. For two successors expand to Xᵢ Xⱼ Xᵢ Xⱼ₊₁ and use the induction three times. Thus the orbit really progresses from Xᵢ to Xᵢ₊₁. Also Xᵢ M=M by induction, since M Xᵢ M iterates Xᵢ on M. None of this requires the Xᵢ to be equal as functions.

O43 starts at Y₀=K M and sets Yᵢ₊₁ b=b Yᵢ Yᵢ. Here Yᵢ Yᵢ=Yᵢ M=M. Both start immediately. The next application to M is Yᵢ iterated n times from Yᵢ. The next self-pair expands to Yᵢ Yᵢ Yᵢ Yᵢ, giving the same result. Finally Yₙ I=M.

## Other positive schemas

The cases below use [tier35.py](../tier35.py). Its prefix checks handle zero and one. Write D x=x x, R x y=y x, F(x)=x^x, T(k) for k iterations of y ↦ n^y from n and U(b,k,s) for k iterations of y ↦ b^y from s.

* O1–4 and O9–10 compose with the bound variable on the left or right, adding one copy per step. The counts are n(n+1), 2n and P+1 respectively.
* In O15, O71 and O77 put Xᵢ=Rⁱ M. Then Xᵢ₊₁ Xᵢ₊₁=Xᵢ Xᵢ=Cₚ. Also Xᵢ₊₁ D=D Xᵢ. Hence n doublings by D give index Fⁿ(n), and either pair followed by M gives n^P. In O21 the last K Cₚ discards its argument.
* O14 and O16–19 start with n K wrappers on Z or M. Each application peels one regardless of the discarded argument. O19 has n² self-applications so n²−n remain after peeling. In O20 the seed λa.M (K a) reduces to K. Iterating a ↦ aⁿ I gives Kⁿ I first, then removes one wrapper per step, ending at Z. O41 uses M in place of I and consumes the last wrapper with I. O48 iterates a ↦ (λb.a (K b))ⁿ I from M, again giving Kⁿ I first and then peeling.
* In O46 the first update at M gives M ((M K M) M)=Kⁿ⁻¹ M. Each subsequent update peels one. O73 starts at M K and appends n copies of Z. The first gives Kⁿ Z. The remaining copies and a final M finish peeling. O109 appends n² copies of K to M. The first two give Kⁿ K. After n more we have K, with an even number left and K K K=K. Finally K M M=M.
* O47 at Cₓ gives K Z followed by x copies of Cₓ. For x≥3 this returns index U(x,x−3,x). For n=2 the two steps give I then Z. O83 iterates a ↦ K (a I M) from I. The first result is K M and each later step raises n to the stored index. The final M exposes T(n−1).
* O61 and O106 use the [two-step calculus](41-finish.md). O34 simplifies to I. O123 and O125 normalize as closed programs to four bits. The unique such closed normal form is I.

These arguments prove existence of the indicated normal forms by β-conversion and confluence. They do not assert strong normalization. Run the [census replay](43-six.md#scope-and-replay) on goblin. In the ledger the input column on positive rows is a proof parameter, not a failure witness. The rules and enumeration are executable, with the inductions given here for review.
