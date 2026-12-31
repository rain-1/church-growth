# 625. An operator can act on its own constructor

A small extension to the [marked block argument](170-blocks.md) handles an operation it previously forbade. We can store a waiting power of the constructor itself **provided we keep track of which side of an application it can meet**. The principal example is 41.206192121. This is the first square from [621](621-strip.md) acting on the input over and over. It always has a computable ceiling. The 37-bit version squares the operator again, and the same proof fails precisely there.

Supply $M=C_n=\lambda f x.f^{[n]}x$ at no cost. Brackets mean iteration, $[f]_r=\lambda x.f^{[r]}x$. Use full normal-order β reduction including under binders without η. Only a literal numeral up to renaming earns its index. Keep the highest index through cutoff N starting at $-1$.

**Claim.** All programs accepted by [the recognizer](../classes625.py) have record eventually below $L=F_{\omega\cdot2}$ in [our convention](167-landmarks.md). This sharpens the bounds for 23 of the remaining possible total rivals to [P](596-pairs.md). None can win that contest. The claim needs only $n\ge4$ and leaves totality itself undecided.

## Two classes and a missing product

Fix one constructor $H a b$ with the original input M as its only possible free variable. Its body uses application, a, b and M. In particular **H cannot capture a changing state**. Define data D by starting with positive numerals of index at least n and adjoining $[H d]_r$ for any previously built datum d and positive r. A bare $H d$ also counts. The height is zero for a numeral and one more than the height of d for each new block. Let E also admit $[H]_r$, including H itself.

| Left | Right | Result |
|---|---|---|
| D | D | D |
| D | E | E |
| E | D | D |

A **positive-height** datum applied to E even gives D. There is deliberately no rule for two unrestricted E operands.

To check H mark a and M with 0 and b with 2. On application with right mark 2 require left mark 0 and return 2. For any other right mark return 0 for two static children and 1 otherwise. Require final mark 1.

First consider ordinary data only. Through height h, positive operators on arguments through h give results strictly below h. Prove this first for height h acting on lower operands, since its entire body then uses lower products. Next let the operand have height h. Work in increasing positive operator height i. Mark 0 is below i, mark 1 below h and mark 2 at most h. A static operator on a possibly top argument is available by the earlier rows or numeral iteration. A top operator on a lower argument was handled first. Repetitions on lower results are available too. This proves ordinary closure as in [170](170-blocks.md).

Now a waiting power of H applied to d simply constructs r new levels. In the converse direction a numeral on a waiting power multiplies the count. To evaluate $H d$ on a waiting power, interpret the same marks a second way. Marks 0 and 1 give D and mark 2 gives E. A static left operand on an E argument works by induction on the positive operator height, because static data stay below the height of $H d$. With a D argument we can already use either a constructor power or the ordinary evaluator. The final mark is 1. Further copies act solely on ordinary data.

Thus a program can start from an input numeral tree and iterate any expression in the state x, M and this one H that type-checks by the three rules with $x:E$. A numerical tree uses only M and application. It has a primitive recursive index by $C_s C_t=C_{t^s}$. The allowed count is any product of such indices given by nested clocks.

| 37-bit ranks | Update |
|---|---|
| 17254371, 17254376, 17254396, 17254397 | $x M H$ for the four bodies $b(a a),a(b a),b a a,a b a$ |
| 17246989, 17254566, 17260484, 17260796, 17260820 | $M(x M R), x M(M R), x(M M)R, x M M R, M x M R$, where $R a b=b a$ |

## Exactly one square is allowed

Two extra clauses recognize iterations of $H H$ even though this subexpression has no type from the table. Both constructors pass the mark test.

* **37.17305293**, $T a b=b M a$. Then $(T T)x=x M T$. This has type E.
* **41.206192121**, $G a b=b(b M a)$. Then $(G G)x=x(x M G)$. If x is ordinary, $x M G$ has type E so the whole product has type E. If x is a waiting power of G, $x M$ is a **positive-height** datum. It therefore takes G to D and x acts on D. This is the extra precision needed for the duplicated argument.

The two placements of the duplicator give different recurrences.

~~~text
41.206192121  λm.m ((λx.x x) (λa b.b (b m a))) m
37.13772261   λm.m (λx.x x) (λa b.b (b m a))
~~~

In the second line $G G$ becomes both the operator and its argument. Its type as a map on E does not entitle us to treat it as a member of E.

## The cost of the new class

For expanded unary size x the ordinary D table uses a polynomial number of stages in the maximum height. Each stage adds a fixed number of counted scans over earlier routines. Thus $F_{\omega+1}(x)$ eventually suffices by [609](609-arguments.md#the-cost-of-a-finite-table-of-product-rules). This covers the expanded size of the result too.

The extended D-on-E evaluation descends in the **left static height**. The large new heights created by applying a constructor power to D are handled wholly by the ordinary table. At each descending step a fixed syntax tree can make only a fixed number of further extended calls. All but the first repetition of a positive operator use D alone. Thus a primitive recursive number of ordinary-table invocations in starting size suffices for one extended product. A fixed number of successor rows beyond $\omega$ covers this cost. Counting out the source updates costs only a further fixed number of such rows.

For readout, if necessary apply M once to turn a waiting constructor power into data. On ordinary data, every M probe lowers a positive height until we reach a numeral. A hypothetical successful index j becomes $n^j\ge j$ at each probe. This bounds all possible scores even when a block itself could hide a literal numeral. The probe count can be charged to the current expanded size. All these estimates are below L eventually and a finite prefix is absorbed by the increasing ceiling.

## Four more ways to use the table

**Three short starts.** Put $K a b=a$. In 14346561 and 14347859 start at $K(K R)$. For the update $x\mapsto M(x M)$ the first two states are $K R,[R]_n$. For $x\mapsto M x M$ they are $K R,R$. Both updates preserve E thereafter. In 13880288 start at $\lambda a b.a R$ and repeatedly supply M. The first two results are $K(M R),M R$, again reaching E.

**Two extra probes.** In 13562696 and 13600058 the body is a waiting power of $H a b=a(a(R b))$. In 13602390 it is a waiting power of $H a=M(\lambda b.a(R b))$. Here $R b$ is written directly as $\lambda c.c b$. Supply M twice. We compute $(H^{[k]}M)M$ where k is the count. At every level the map sends ordinary reversal data to data. One level uses two or n calls of the preceding map, with one new reversal before each call in the second case. Thus the number of base calls is at most $(n+2)^{k+1}$, primitive recursive. Each uses the preceding budget. A literal index j before the two probes would give $C_{n^{n^j}}$ afterwards, sufficient for the bound.

**Three numerical maps.** Ranks 14347872, 14347875 and 14347886 iterate $x\mapsto M x M$ from a seed $H a b$ with body $b(a b),a(b b),a b b$ respectively. More generally the body may be any application expression of numerical b, M and saturated calls of a on numerical expressions. If a maps numerals to numerals the body is numerical. Thus $H^{[n]}M$ is such a map, and the second update gives a numeral. Subsequent updates on numerals are numerical. The number of calls per map expansion has a fixed syntactic bound. This takes only primitive recursive arithmetic. A map need not itself be a literal numeral.

**Four argument lists.** Set $V a b=a b b$, $J a b=b b$. After the reductions in the [ledger](../results/round626/ledger.csv), ranks 14337738, 19227949 and 19229973 give $V^{[n]} V M$, while 17570475 gives $V^{[n]} J M$. More generally allow a numerical tree as the last operand N and a product clock k. The result is the seed on N followed by k additional copies of N. Both seeds give numerals after the first two operands. The rest is primitive recursive exponentiation.

## Replay

Run **python3 -B -m unittest test_classes625** and **python3 -B frontier626.py**. The tests include rejection of an operator capturing the changing state. The proof of the height and cost inductions is handwritten.
