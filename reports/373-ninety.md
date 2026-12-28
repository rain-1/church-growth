# 373. Trading a copy for a taller clock

> **Lean update.** [Report 374](374-fourth.md) proves the missing rank certificate and a stronger gap using the other program's full output size. The original account follows.

**A comparison for review.** Under full β-normalization without η, the 87-bit term below has a strictly larger unshared BLC normal form than [Patcail's 90-bit entry](https://wiki.bbchallenge.org/w/index.php?title=Lambda_Calculus&oldid=13469#Champions). The argument combines a **handwritten rank assignment** with a checked comparison of natural numbers. The [87-bit lower bound](../REVIEW-87.md) is fully proved in Lean independently of this argument.

## The two programs

Let $M=C_2=\lambda f x.f(fx)$ and let $H_c=\lambda g a b y.y\,g\ldots g\,a\,b\,y$ with c occurrences of g. Application associates to the left. The one-based displays and BLC literals are

~~~text
87   (λm.m m m H₂ m m m m) M
     (\111(\\\\144321)1111)(\\2(21))
     010001010101010101101010000000000101010101101111011110111011010101010100000011100111010

90   (λm.m m H₃ m m m m) M
     (\11(\\\\1444321)1111)(\\2(21))
     010001010101010110100000000001010101010110111101111011110111011010101010100000011100111010
~~~

Starting at the 90-bit term, deleting an application of index four saves seven bits. Spending four of them on an application of index one changes the clock from $M M$ to $(M M) M$. Since $C_a C_b$ reduces to $C_{b^a}$ for positive indices, the heights are now 4 and 16 respectively.

For the corresponding c put $X_0=M$ and $X_{i+1}=H_c X_i$. The residual computation in each case is $X_h M M M$. Write $C_p,C_q$ for the answers at 87 and 90 bits respectively. Put $B_i=D_0D_i0$ and $f=F^B_{B_{11}}$ using [352](352-branches.md). We show

$$
q < f^{[3]}(4) < 2^{f^{[4]}(4)} \le p .
$$

Since the unshared sizes are $5q+6$ and $5p+6$, this orders the actual outputs. Comparing two advertised lower bounds would not suffice.

## What remains to check by hand

[Bridge.Review](../OrdinalBridge/Bridge/Review.lean) checks the source, the height-four launch and a full normal form of index $q=2^{2^m}$ for the 90-bit program. Here m is the number of saved outer applications in a [raw run](../Church/Evaluation.lean). The sole premise of `compare90` is `Rank90`. For every such run it asks for a notation a and a length k such that

$$
\mathrm{Chain}(2,a,4,k),\qquad a<B_{11},\qquad m\le k .
$$

The 4 in [Chain](../OrdinalBridge/Bridge/Control.lean) is the initial number of physical nodes. Each link must strictly lower a legal countable rank. At each state of physical size S the rank must be at least $B_1$ and cost at most $2S^2+2$. The next size must be at most $21S$. Here is the construction, specialized to this source.

### From the run to a controlled sequence of trees

Represent an application $U V$ by adding U as the last child of the root of V. Read each atom i as $X_i$. Use **the start before the first move**. Its labels from root to active leaf are $0,0,0,4$. Paint each node by the maximum raw label at distances zero, one and two below it, counting itself. The painted path is $0,4,4,4$. The zero root is already the sentinel. Use four singleton chains.

Take k to count the save, zero and positive constructors in the run, excluding the terminal case. Only a save contributes to m, giving $m\le k$. The [saturation invariant](../Church/Saturation.lean) keeps the first three raw layers zero. No raw step introduces a label above 4. In particular the painted root stays zero throughout.

Use the simulation of [315](315-hydras.md#compiling-a-step). At the painted level the following choices suffice.

* A save deletes the active leaf. A zero with at least two operands repeats the residual parent twice. See [simulate](../Church/PaintSpine.lean).
* For a positive head $j+1$, the nearest ancestor painted at most j is at distance $3+s$. Perform one context copy with $r=1+\max(0,3-s)\le4$ nested blocks. Trim, contract and lower to obtain the target painting. This is the choice in [nest_target_count](../Church/Nest.lean) used by [simulate_pos](../Church/Positive.lean).

To account for contractions, represent each logical node of paint i by a nonempty unary chain of paints at least i, with the logical children on its last node. A logical lowering reuses the same chain. Contracting an only child of paint at least i concatenates its chain to the parent's. These changes have zero physical cost. For an active leaf trim its spacers and lower the exposed leaf to the indicated paint.

At a repetition propagate the zero trigger through each parent spacer by duplicating the residual node and trimming the second copy to zero. The surviving pair at the outer end consists of two copies of the residual chain. At a positive copy the nearest physically eligible ancestor may be farther away. In each new block remove the side branches strictly above the intended ancestor's chain. This leaves an extra unary path with paints greater than j below the new head j. It represents the desired node with spacers. In both operations the original waiting branches outside the edited region stay in place. [359 §1](359-upper.md#1-hide-a-contraction-inside-a-unary-chain) supplies the full construction.

Thus every raw step includes a strict physical move. Measure sizes only at raw boundaries. Repetition costs at most $2S$, deletion at most S and the copy at most $(1+r)S\le5S$. All are within $21S$. The outermost sentinel survives, and no physical paint exceeds 4.

### The rank

Choose a fresh auxiliary index $H=10$ throughout. For a physical node $v=i[F]$ define

$$
A(v)=M_i(F)+D_H R(F),\qquad V(v)=D_i A(v).
$$

Here R is the decreasing list of the V values of the forest roots with repetitions. $M_i$ is the maximum of zero and the A values visible along paths with every paint at least i. Addition is ordinal addition. Use V of the physical root as rank.

[359 §§2–3](359-upper.md#2-a-rank-with-a-visible-prefix) prove legality and strict descent for the physical moves just used. The crucial point is that the copied forest has smaller R even when low thresholds reveal larger arguments. The old $D_H R$ pays for a finite sum of smaller such principals. Each raw link contains at least one of these strict moves, and reinterpretations leave V unchanged.

At the sentinel the argument is a nonempty sum of index-10 principals, so $B_1\le V<B_{11}$. The [notation cost bound](359-upper.md#4-controlling-the-size-of-the-descent) is $2S^2+2$, initially 34. Taking the ranks at the k+1 boundaries now gives `Rank90`. This last passage from the actual run to the chain is the handwritten part.

## Why three calls already suffice

Set $x=f(f(4))$. The checked exponential estimate gives $f(4)\ge16$ and $x\ge 2^{16}\ge256$. This pays for the starting size, the base 2 and the cost of the successor of a. [Chain.below87](../OrdinalBridge/Bridge/Control.lean) applies the controlled descent estimate and the numerical comparison of [358](358-uniform.md) to obtain

$$
 2^{2^m}<F^B_{a+1}(x)\le f(x)=f^{[3]}(4).
$$

One further call strictly increases the result. [Records.review87](../Church/Records.lean) supplies the final bound on p. Lean checks the implication from `Rank90` through to the strict inequality of normal-form sizes. No assumption of unrestricted monotonicity in the ordinal index occurs here.

## Reproduce and challenge the comparison

~~~sh
python3 -BO cg_independent87.py .
python3 -B upper61.py
(cd OrdinalBridge && lake build && lake env lean Audit.lean && lake env leanchecker Bridge)
~~~

The [first check](../cg_independent87.py) independently parses the two sources and evaluates their clocks. The [second](../upper61.py) exercises spacer handling and rank descent on 1,291 small trees, including 774 copies requiring actual pruning on an extended path. It tests a finite model of the argument. No exhaustive simulation of the 90-bit run is claimed. For the ordinal dependencies see the [bridge instructions](../OrdinalBridge/README.md).

The best place to look for an error is the preservation of the chain representation when the physical and logical copy anchors differ. A challenge to that lemma would affect this comparison while leaving the 87-bit lower bound intact. We draw no conclusion here about the 94-bit program, the maximum at 87 bits or numerical values in another choice of fundamental sequences.
