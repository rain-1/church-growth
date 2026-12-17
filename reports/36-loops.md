# Self-application as arithmetic on repetition counts

The 33-bit program

    000101011000011010000101101101010
    λn.n (λx.x x) (λx.x n x) n

returns a Church numeral on every input and eventually beats **every** always-numerical program through 32 bits. It is the fastest program in the placed subset of [this edition](38-order.md). The remaining growth frontier prevents calling it the overall winner at 33 or 34 bits.

Use full β-normal forms without η and count unshared bits. On Cₙ write M=Cₙ, D x=x x, and A x=x M x. Inputs zero and one are checked directly. Fix n ≥ 2 and define

    a(0) = n
    a(k+1) = a(k)^(n^a(k))
    J(k) = k a(k)
    L(k) = J iterated k times from k.

**Claim.** The answer is C indexed by a(Lⁿ(1)), where the superscript on L means iteration.

On a positive numeral Cₓ, A gives C indexed by x^(n^x), by the Church exponentiation law. Write Bₖ for the k-fold composition of A. In particular Bₖ M has index a(k). Now apply A to the operation Bₖ itself.

    A Bₖ = (Bₖ M) Bₖ = C indexed by a(k), applied to Bₖ
         = B indexed by k a(k).

The last step composes k repetitions a(k) times. All these equalities hold by β-conversion. For k=1 the composition written with a binder agrees with A because A already starts with a binder. By induction Bⱼ Bₖ is B indexed by J iterated j times on k. Taking j=k gives

    D Bₖ = B indexed by L(k).

Starting at B₁, the program performs that update n times and supplies M. This constructs a finite numeral and proves normalization. The multiplication by k in J matters. Self-application changes how many times the next self-application runs.

## Two steps already win

Put F(x)=x^x, G(x)=F iterated x times on x. The [previous champion](31-leaders.md) returns index G iterated n^n times on n. Write Tⱼ for j steps of y ↦ n^y from n. We have a(k) ≥ T indexed by 2k. For k ≥ n, T indexed by k exceeds k², and a square lead over y persists against F since y²>2y logₙ y for large y. Hence

    J(k) ≥ a(k) > G(k)².

In fact the shorter 33-bit construction `000101000101101010000101101101010` applies (A A) A to M. Its index is a(J iterated a(1) times from 1). After the first J update the state is a(1)=n^(n^n). More than n^n further updates remain, so this already exceeds the old champion. There is a 34-bit spelling as well.

The first D update gives B indexed by a(1). The second gives B indexed by J iterated a(1) times **from a(1)**. This strictly beats the shorter construction by monotonicity. Every remaining D update increases the count again.

## Two intermediate relatives

The words Aⁿ A and (Aⁿ)(Aⁿ), finally applied to M, yield a(Jⁿ(1)) and a(Jⁿ(n)). Here Aⁿ means composition, implemented by M A. They are laws 1291 and 1292.

They beat old rank three, which iterates U(y)=F iterated F(y) times from y, n times. Start with x=J(1)>F(n)². If x>F(y)² then a(x)≥T indexed by 2x exceeds F(U(y))². Indeed a tower of height y already beats y², so y+F(y)+1 levels suffice by the square-lead argument. Apply n−1 more J updates, then the final a. The larger relative wins too.

For the upper comparison a single arithmetic update z ↦ z^(n^z) is at most F(F(z)) for z≥n. Thus J(x)≤F iterated 2x+1 times on x, below two G steps for large x≥n. The larger relative is bounded by 2n+2 G steps from n. The quadratic clocks in [note 38](38-order.md) dominate this.

## Check

Run `python3 extend.py 33 34` and `python3 order34.py` on goblin. [The structural checker](../higher.py) and [growth recognizers](../lifts.py) recognize these shapes with independent small-input checks in the strict census. The inequalities are mathematical proofs, without a formal proof assistant or a computed least comparison threshold.
