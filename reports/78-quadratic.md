# The triangular hierarchy inside two 37-bit terms

Consider the [37-bit reducts](../results/37/bounds.csv) C140 and C141. Use M=Cₙ with n sufficiently large, full β-normal forms without η, and index y before the score 5y+6. All programs here are already strictly numerical by [note 65](65-census37.md). Put g₀(x)=x^n and gᵢ₊₁(x)=gᵢ^\[x](x) where brackets denote composition count.

Start with K M, iterate one of these constructors n times, then apply the result to M.

    C140    X ↦ λb.X (b X) b
    C141    X ↦ λb.b X X b

The first update gives M for either. Write m=n−1 for the remaining updates. The two answers lie between g at level d−1 and g at level d+1 on n, where

    C140    d = 1 + m(m−1)/2
    C141    d = 1 + m(m−1)/2 + m−1.

Thus they lie above all our linear-depth examples and below depth n². They are strictly ordered in the displayed direction. The difference of m−1 levels comes from one change in associativity. These bounds also hold for the records. All numerical recurrences used below are nondecreasing in n and increasing with the number of levels on the tail, or one can use the increasing upper and lower bounds directly.

## Counting the right operand

Number the maps X₀=M, X₁,… after the first update. Put hᵢ(x) for the numerical action and rᵢⱼ(s) for the multiplicity of Xⱼ when Xᵢ is applied to s copies of Xⱼ in composition. These powers really are powers of the same object by [right-rank preservation](51-depth.md). Use i,j positive, zᵢ=rᵢᵢ, and δ equal to zero or one in table order.

    h₁(x) = x^(n^(nx))                 or x^(n^(n^x))
    r₁ⱼ(s) = s (hⱼ^[s](n))^n          or s n^(hⱼ^[s](n))

    tᵢ(u) = zᵢ(u)                      or zᵢ^[u](1)
    hᵢ₊₁(x) = hᵢ^[tᵢ(x)](x)
    rᵢ₊₁,ⱼ(s) = rᵢⱼ^[tᵢ(c)](s)       with c = rⱼᵢ^[s](1).

Indeed b Xᵢ with b a numeral gives x copies, and with b a block gives c copies. In the next application C140 acts once on that whole block. C141 makes that block act on one copy. This gives t in both equations. The last b supplies the original argument to the resulting power. The base rows follow by applying M to a numeral or the numeral to M. All maps increase, all count functions take 1 to at least n and at least double positive arguments, by induction on the pair of ranks.

## A calculus for the level

A map of degree d here is bounded above by a fixed number of g_d steps on x≥n, and **two** calls to it from x suffice to reach g_d(x). We use this only with increasing maps that at least double and have the stated starts. An s-fold loop of a degree-d map starting at 1, n or s has degree d+1. For the upper bound a first g_d₊₁ step supplies more than C s+C calls for any fixed C, so a second pays for the loop. For the lower bound the first loop reaches at least 4s for large s, even from 1. The second can reach s in s calls and then pay twice for each of s steps. The same bounds apply for numerical loops starting at s. For an upper estimate on an arbitrary loop of length c, use two g_d₊₁ steps on the maximum of c, n and its start.

These rules prove the following by induction, putting dᵢ for the degree of hᵢ.

    degree(rᵢⱼ) ≤ d_max(i,j) + min(i,j)
    equality when i≤j
    d₁=1,      dᵢ₊₁=dᵢ+i+δ.

More explicitly, a first row r₁ⱼ costs dⱼ+1 by the loop rule. The elementary powers and product fit in two more steps. The upper estimate at (i+1,j) is the maximum of the bounds at (j,i) plus one, (i,i) plus δ and (i,j) plus one. Each fits the displayed upper bound by substitution. When i+1≤j, the last loop alone has at least s repetitions, which proves the matching lower estimate. Hence zᵢ has degree dᵢ+i. The count tᵢ has that degree plus δ. The numerical output exceeds this count, and its loop adds at most dᵢ+1 as a candidate for the maximum. This proves the recurrence for d.

The constants can be uniform. Each variable loop resets the upper estimate to two calls. The unlooped zᵢ case in t uses the diagonal estimate, whose two subloops are at strictly lower degree or equal in their upper charge to the target. In the diagonal formula the unlooped zᵢ₋₁ is strictly lower, so it costs at most one target call. Even off the diagonal zᵢ₋₁ has degree ≤dᵢ, below the bound for the pair. Thus ten upper calls suffice everywhere. The induction can construct hᵢ first, then fill pairs with maximum i by increasing smaller rank. For a lower bound at the single input n, use the actual loops. The diagonal rᵢᵢ(n) contains at least n steps of a map for which two suffice at the preceding degree. Thus it exceeds one preceding-degree step. The same holds for a loop zᵢ^\[n](1), spending at most two steps to reach n. Since hᵢ₊₁(n) exceeds tᵢ(n), the claimed lower bound follows.

[rank37.py](../rank37.py) recognizes either constructor after any positive stack of n iterators, with or without the initial K. The [certificates](../results/records37/degrees.csv) give the two degrees. The finite triangle replay tests the induction arithmetic. The proof above supplies uniformity for unbounded m.

## Separating the linear-depth relatives

Use V(a)b=b a b and the notation of [note 59](59-multiplicity.md). Let R(k,u) be the numerical action at n after k updates a ↦ a (V(a)) from Cᵤ. With fᵢ the action of a single constructor and qᵢ its multiplicity, the result is fₖ^\[qₖ](n). For u=n these are exactly the recurrences of note 59. For u=P=n^n replace n in the seed and in the first count row by P, keeping the last probe n.

C139 uses X ↦ λb.b (X X) b from K M. Its first map is V(M), and now qᵢ counts the **self-pair** of the ith map. Its action is just fₙ(n) without a final qₙ repetition. The count recurrences of note 59 still hold with q₁=r₁₁(1) and qᵢ=rᵢᵢ(1). This increases every qᵢ compared to the ordinary version. Indeed the outer repetition count defining rᵢᵢ(1) is rᵢ,ᵢ₋₁(qᵢ₋₁)>qᵢ₋₁. Monotonicity proves the assertion at all smaller pairs first. Thus fₙ(n) beats R(n−1,n), old C47.

For the opposite comparison fix maximum rank j. At arguments bounded by w≥max(n,u,q₁,…,qⱼ₋₁), single fᵢ calls for i≤j cost at most a fixed number of gᵢ calls from w. Indeed the repetition count qᵢ₋₁ x is ≤w², absorbed in two higher-row calls. By the same induction the bound for rᵢₖ is four gᵢ₊ₖ calls, using the two successive loops, starting at w and raising the bound after the first. At i=1 allow two additional calls for the final product. It follows inductively that qⱼ is below ten g₂ⱼ calls from n, since a single g₂ⱼ step absorbs all the earlier constants. For the ordinary qⱼ this follows also by bounding its loop over rⱼ₋₁,ⱼ. Consequently C139 costs fewer than twenty g₂ₙ₋₂ calls. Ordinary qₙ exceeds g₂ₙ₋₁(n). Indeed fₖ dominates gₖ, r₁ₖ has the two-call lower estimate at k+1, and each next row contains at least s repetitions of the preceding one. The outer qₙ₋₁ copies from 1 suffice for the last two calls from at least n.

This gives the ascending chain after C47.

* C139, then C177 giving E(R(n,n)) with E(x)=n^x.
* C97 applies the whole final map n times at n. Its second application already beats E of the first since fₙ≥gₙ.
* G446 gives R(n,P). Its multiplicities exceed n times the unprimed ones, starting at P and using the spare applications of a doubling map at every subsequent update.
* C140, C141, then G634 at depth n² by the bounds above.

G591 gives R(P,n). The same lower proof puts it above g₂ₚ₋₁(n) with subscript P=n^n. This beats all boundedly decorated P-level families with n repetitions from [notes 71](71-seeds.md) and [74](74-windows.md). The upper bound through 2P+2 puts it below G595, whose level is n^(n²). This gives **sixth place** to a program with no explicit self-referential loop clock in the source.

Run `python3 records37.py` and `python3 -m unittest test_transport37` on goblin. These comparisons use the specific constructors and growth hypotheses. The rank calculus does not decide every rank-preserving update.
