# 524. An eraser can refill the stack

Read [the prover](../algebra524.py) and [the tests](../test_algebra524.py). During grammar discovery we can leave an argument unexamined until something actually tries to use its head. This avoids spending the proof budget on computations hidden behind erasers. The surprising part is what happens when an eraser itself reaches the head.

Use $C_n=\lambda f x.f^{[n]}x$, with brackets denoting iteration. Supply $M=C_n$ freely. Only a literal $C_k$ in full normal-order β-normal form scores k. There is no η rule. Each automatic success bounds the running maximum by a constant depending on a finite prefix. The following two all-input calculations go beyond that automatic conclusion. Write $K a b=a$, $I a=a$, $D a=a a$.

## The power inside the erased argument

Rank **32088994**, 38 bits.

~~~text
00010110000001011101100101110100011010
λm.m (λa b.a a (a b (λc.b))) m
~~~

Set $T a b=a a(a b(K b))$. The result is $T^{[n]}M$. At zero it gives zero. At one it gives $\lambda b x.b(K b)x$, a miss. **From input two onward it immediately exposes a lambda after the outer iteration is unfolded, but has no head normal form.**

For $n\ge2$ write $Q=M M=C_q$ where $q=n^n$, and $B=T M$. Then

$$
 B u x=\big(u^{[n]}(K u)\big)^{[q]}x,
 \qquad B(K u)=Q u .
$$

Indeed $(K u)^{[n]}$ ignores its final argument and returns u. Put $P_p=\lambda z.B^{[p]}z$ for positive p, writing $P_1=B$ since B is itself a lambda after one contraction. Then $Q P_p=P_{pq}$. Observe

$$
 B P_p x\to^* Z^{[q]}x,\qquad
 Z=B^{[pn]}(K P_p).
$$

The leading copy of Z must act on at least one argument. To expose a weak head, $B v$ applied to an argument must demand v with at least one argument, by the equation for $B u x$ and positivity of both counts. Consequently we demand the innermost two copies of B on $K P_p$, still with an argument. There we have

$$
 B(B(K P_p))\to^* B(Q P_p)\to^* B P_{pq}.
$$

We are back at the original call with a new argument and a **multiplied exponent**. Formally take the least finite weak-head cost of any $B P_p x$. The first contraction is at the head. All the displayed forward β reductions cannot increase the remaining cost by [the head-step lemma](115-spine.md). The demanded prefix has cost at most that of the entire call. This contradicts minimality. The argument allows arbitrary x and does not require the surrounding program to be nonerasing.

In particular $B B$ on any argument diverges at weak head. Thus $(T B)b=B B(B b(K b))$ diverges at weak head. If A has that same behavior on every argument, so does $T A$ by its initial $A A$. Induction from the second iterate proves the claim. In fact the return proof works whenever $B u x=(u^{[r]}(K u))^{[s]}x$ with fixed $r\ge2$, $s\ge1$. The exponent update is $p\mapsto ps$.

## Why precisely four wrappers survive

Rank **24669230**, 38 bits.

~~~text
00010001101001100001011100110000011010
λm.(λa.a a) (m (λa.m (a (λb c.b)) a))
~~~

Let $F x=(x K)^{[n]}x$ and $Q=M F$. The result is $Q Q$. Its **numerical domain is empty**. More precisely, zero gives I. For positive inputs we obtain

| Input | Result up to β |
|---|---|
| 1 | $K Q$ |
| 2 | Q |
| Odd, at least 3 | No weak head normal form |
| Even, at least 4 | $K^{[4]}Q$ |

For positive n, $F K=K$ since $K K$ is constant with payload K. So $Q K=K$ and $F Q=K^{[n]}Q$. A stack of at least two wrappers loses exactly two, because for $p\ge2$,

$$
 F(K^{[p]}Q)=(K^{[p-1]}Q)^{[n]}(K^{[p]}Q)
             =K^{[p-2]}Q .
$$

At just one wrapper something different happens.

$$
 F(K Q)\to^* Q^{[n]}(K Q)\to^* F^{[n^2]}(K Q).
$$

Every F demands its operand at the head. Since the return spends a head contraction, $F(K Q)$ has no weak head normal form. At odd $n\ge3$ the n steps from Q reach $K Q$ at time $(n+1)/2$ with at least one step left. The loop is unavoidable.

At even n we return to Q at time $1+n/2$. For n equal to two this is the end. Otherwise $n/2-1$ steps remain. The first builds n wrappers, then $n/2-2$ steps remove two apiece. Exactly four survive. At one only the first step is taken. Finally Q normalizes on every positive input to one lambda with the fresh variable at head in the body, since F sends a neutral normal form to a normalizable neutral term. Neither Q nor those wrapped forms are numerals.

Compare [522](522-capture.md) for a neighboring program in which the return depends on divisibility by three.

## Proving a score bound without finding either recurrence

[518](518-flow.md) gives a finite grammar of heads. Here we retain its alphabet of closures, numerical heads, powers, the two rigid test variables f and x and unary chain nodes $f\,b$. A variable x with arguments or an f with at least two arguments can be forgotten forever. In the exposed result $P M f x$, any score k must yield an f-chain of length k ending at x.

The new rule is to distinguish **a suspended application from a demand to inspect it**. Each address has a flag. For a demanded address a the set $H(a)$ has to contain every possible observable head. For an undemanded ordinary address a there is no restriction. In particular an empty table entry at such an address gives no evidence that a call diverges. We still require exact construction of direct numerical and power addresses as in 518. Those special addresses cannot acquire arbitrary values by weakening.

* Seed demand at the probed answer. If the result of an application is demanded, demand its operator. For every possible lambda head, read the body in the extended environment and demand that result. Its heads must flow to the application. The argument address can be passed intact without any demand yet. A numeral head creates a power. A power acting on an operand invokes the induction below.
* When two closures share the same truncated name, optionally pool all captures at a given environment position into an ordinary address. If that address is demanded, demand every contributing address and require inclusion of all their heads. The same choice is available for the base operators of powers. The two choices are independent. Shared occurrences can denote different terms. Pooling loses correlations but can give a much smaller proof.
* For parameters $u\ge1$, $d=1$ or 2, interpret each numerical and power count as a member of $u+d\mathbb N$. This set is closed under raising one member to the power of another and multiplying two members. For a power of g acting on b, propose a summary w. Require
$$
 H(g^{[u]} b)\subseteq H(w)\subseteq H(\mathrm{result}),
 \qquad H(g^{[d]} w)\subseteq H(w).
$$
  The iterates in this test are address lookups in the application table. All four displayed addresses must be demanded. Induction on the excess number of d-blocks gives the result for every admissible count. For period two, require independent proofs at u and $u+1$, covering both parities.

* Require demand along every reachable chain edge before using the path test of 518. If there is no path to x, a hit is impossible. Otherwise bound the score by the longest path after removing vertices with no path to x. A cycle on the remaining reachable paths makes the test abstain. A separate mode follows power tags at the unprobed result, demanding every visited operator, and requires the [guard of 503](503-guarded-tables.md) on every remaining lambda. That mode only excludes positive scores.

The queue and choice of names affect search only. The checker rereads the source and every forced application and checks all the inclusions, including those from each capture into a shared slot. Soundness follows by the finite evaluation induction of 518 with one extra weakening rule. At an ordinary undemanded address any term is admissible. Weakening **into** a demanded address requires inclusion from a source that is itself demanded. No unexplored ordinary address can supply such a premise. In a demanded application the left evaluation therefore still exposes a listed head or a permanently wrong arity. On contracting a closure the typed operand is available, even if it is suspended. If evaluation ever inspects it at a demanded position the rules have already imposed the corresponding obligation. Every recursive use of a body or power expansion spends a head contraction. There is no assumption of termination for arguments or of survival for individual occurrences. This proves safety of omitting entire application subtrees.

For 32088994 the successful grammar at policy 7 has 156 application entries, 25 of which have undemanded result addresses. The probed answer has only power tags, never the required chain. A tag is an upper approximation, so this is also consistent with the absence of any weak head. The search concludes `miss` for $n\ge2$. The growing return law above is a hand refinement, and specifically explains why the apparent power can never turn into a numerical answer.

## Reproduction and limits

Run `python3 -B algebra524.py` and `python3 -B -m unittest test_algebra524`. The solver tries the ten policies in `POLICIES` in order. The first number in a success label gives the zero-based policy index. For a width-two policy the two conclusions follow in order of increasing cutoff. Search limits or failure on a parity branch supply no evidence.

| Bits | Accepted independently | Lost forcing every application | Lost without pooling | Lost dropping parity policies |
|---:|---:|---:|---:|---:|
| 38 | 14 | 3 | 10 | 1 |
| 39 | 33 | 7 | 26 | 3 |
| 40 | 41 | 6 | 30 | 2 |
| 41 | 134 | 47 | 75 | 9 |
| Total | 222 | 63 | 141 | 15 |

The input is the [post-520 pool](../results/round514/) of 5,089 programs. Each deletion reruns the method on its own successes only, keeping the other settings. Losses may overlap. The largest measured effect is sharing information about different captured values and power bases. Exact environments can make the grammar too large even when most of the distinctions never matter. These are measurements at fixed budgets. They establish no lower bound on proof difficulty.

The tests cover finite β identities in the two examples, corruption of required demand flags and captures, both residue classes on small sources through 17 bits and refusal of the 93-bit universal witness. Numerical observations that exceed the evaluator budget are ignored. The general claims are mathematical arguments supported by executable checks, without a Lean certificate.
