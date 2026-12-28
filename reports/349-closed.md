# 349. An 87-bit closed candidate for BBλ

The adjacent three-copy program appears in [Tromp's BO.lam](https://github.com/tromp/AIT/blob/master/fast_growing_and_conjectures/BO.lam). The [Busy Beaver Wiki](https://wiki.bbchallenge.org/wiki/Lambda_Calculus) credits Patcail for its 94-bit instance. Delete one copy of g in that instance. This gives a concrete test of the two-copy results against a closed-term benchmark.

~~~text
(λm.m m m (λg a b y.y g g a b y) m m m m) (λf x.f(f x))
010001010101010101101010000000000101010101101111011110111011010101010100000011100111010
~~~

**Claim under the handwritten proofs of 340 and 342–347.** Under full β-normalization without η this closed term returns a literal Church numeral of index strictly greater than $F_{L_{11}+1}(4)$ with the [sequences of 345](345-klammer.md). Its normal form size therefore exceeds $5F_{L_{11}+1}(4)+6$. This is a lower bound candidate. Priority, external verification, and comparison to bounds with different ordinal conventions are open.

[Patcail's final page](https://docs.google.com/document/d/1xlzaEQGarqnCocf4R2UWfqE3ck8YF_P32CmYxGXLhAI/export?format=pdf#page=26) already raises the two-copy function. [350](350-audit.md) independently replays the bits and strengthens the bound by keeping more of the copies. [351](351-collapse.md) places the indices below Bachmann–Howard.

## Why input two works

The bare 61-bit function D and this closed term are different. Two extra variable applications in the initial clock cost eight bits. The application and literal two cost another eighteen. On $M=C_2$, the clock $M M M$ gives $C_{16}$ by β. The term therefore starts at $X_{16} M M M$, with $X_0=M$ and $X_{i+1}=H X_i$ for the two-copy H. [340](340-paths.md) supplies termination.

[346](346-trigger.md) used $n\ge4$ to pay for internal repetitions. At base two use the [fan of 342](342-projection.md) instead of lowering a positive disposable to zero. Every such repetition in the compiler acts at depth at least three. In a predecessor it acts two edges below a node at depth at least one. On a return it acts one edge below a child still at depth at least two. The disposable is a 1, including the spare on the item for one. The third residual ancestor Y always has $\nu(Y)\ge4$ so these fans afford four copies. The variable requests also work since $2^{\max(4,x)}\ge 2x+4$ for $x\ge2$. The waiting siblings used for recursive requests are unchanged. This establishes the same code inequality at base two.

In the [launch of 347](347-levels.md#a-sibling-keeps-the-high-label) use height 16. The first bare zero at depth seven gives two copies, enough to protect the first and expand the last. The trimmed copy at depth eight has label 15, so a four-copy fan is available there. Use four-copy fans at the following disposables at depths seven and six as well. The last fan at depth five needs four copies. The saved trigger label is 13, encoding level 11. The projection yields $Z M M M$ for $Z=M(M C)$ with C the level-11 code. Since $Z M=C^{[4]}M$ and $\nu(M)=4$, the four calls guarantee $\nu(Z M)\ge F_{L_{11}+1}(4)$. As in 347 the finished index is at least $2^{\nu(Z M)}$.

## Reproduction

~~~sh
python3 hydra_87.py
~~~

[Finite check](../hydra_87.py) checks encoding, the clock, the launch and three successive local code edits at each of four levels and three requests. It uses the fan inequality as a lemma. It does not evaluate the final numeral or certify a world record.
