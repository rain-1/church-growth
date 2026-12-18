# Measuring a pair of list updates

Use full β-normal forms without η on M=Cₙ, and compare the largest numerical index reached through n, equivalently the maximum unshared size 5x+6. The [programs](../results/37/bounds.csv) here have already passed [strict numericality](65-census37.md). All estimates concern large n. Use E(x)=n^x, P=n^n, Q=n^P, s=n², T(j)=E^\[j](n), F(x)=x^x, p=floor(n/2), r=floor(P/2), U(x,j,y) for j powers of base x from y and Zₓ(y)=x^(y²). Powers of functions count applications. R(x) appends the operand Cₓ.

## The interpreter

[lists37.py](../lists37.py) looks for one alternating subterm inside an application tree of numerals. It reads a left stack of numerical iterators, multiplying their clocks, and recognizes both a numeral seed and an initial K M which costs one update. The [generated laws](../results/records37/lists.csv) record the remaining clock, seed, two-step map and two terminal expressions. Even and odd refer to the **remaining clock**. Evaluate the step floor(clock/2) times to get x, then use the indicated tree. Its parentheses mean application. A numeral on the left of another numeral raises the right index to the left index. On a list it multiplies the length. A list on a number applies its map that many times.

Here are the two-step laws, with a the current term and x its numerical index. In the first two lines l is the number of right-nested applications of a to the indicated operand.

| Operand | Odd state | Two-step index |
|---|---|---|
| R(a) | R(x) to power x^l | U(x,(x+l)x^l−2,x) |
| R(M) | R(n) to power x^l | T(l x^l) |
| λb.b (b a), l=1 | Zₓ to power x | Zₓ^\[2x³+3x−2](x) |
| λb.b (b M), l=1 | Zₙ to power x | Zₙ^\[x+1](n) |

The first three are the pair expansions in [note 61](61-list-clocks.md). In the last one the map J b=b (b M) satisfies J J=J(J M). Consequently J^\[x] J has index Zₙ^\[x+1](n). This also proves the C54 identity by taking 2n updates from M. Its first round agrees through n steps with the lower squared-exponent loop, then takes Zₙ instead of a plain E. More precisely the lower comparator is the second insertion at 2133.0004, x ↦ x raised to Zₓ^\[x](x). The upper is row 1775 with y ↦ y^(y²) repeated n times and an outer n-power. The latter leads after two inner steps since the base increases.

## Additional pair expansions

Write W for the odd state. K M as initial seed contributes a preliminary step to M unless indicated. The order table in [lists37](../lists37.py) and [tails37](../tails37.py) uses the following reductions.

* G481 uses W=R(F(x))^\[x]. The next result starts with W W, a string of 2x copies of F(x), then adds another x. The two-step index is U(F(x),3x−1,F(x)).
* G489 uses W=R(x)^\[k], k=x^n, since M Cₓ has index x^n. On the next update W acts n times on R(W). The result is U(x,(x+n)k−2,x).
* G487 starts at P after its first update. W=R(x)^\[nx]. Now take U(x,(x+1)nx−2,x) and raise it to n.
* G563,564,566 start at I. From index x the list lengths of R(n) are nx,nx,x^n. The paired updates are T(nx+n−1), T(nx)^n, T(n x^n) respectively. Indeed the next application appends nx terms to a list of length n, applies M after appending nx to R(n), or appends n x^n terms to R(n). At I take x=1 since the initial lists have lengths n,n,1.
* C53 has W=J^\[x], J b=M b M, numerical action y ↦ E(y^n). Since J J=M J M the pair is J^\[x+n−1](n). The final state is repeated n times on M.
* C143 has W=J^\[x], J b=X (b X), X=Cₓ. Its numerical action is y ↦ x^(xy). Write B b=W (b W). Then W B=J^\[x−1](X (B X)), B X=W(X W)=J^\[x](J^\[x²]). When J acts on a power J^\[k] it gives J^\[k](x) raised to x. Thus the return uses x²+2x−2 full powers, with two extra scalar xth powers.
* C144 has W=J^\[x], J b=b X X. Here B b=b W W. In W B the first J gives B X X=J^\[x²] W X. The first J on W gives W X X. Thus there are x+(x²−1)+(x−1) double powers and two single powers, all base x.
* For C157,158,159 start at I. The first two updates give Q,P,Q respectively by substitution. Subsequently W=J^\[x]. For C157, J b=X (b M) acts by n^(xy). The first J on B b=W (b M) gives X(W P), then take x−1 more J steps. For C158 and C159 the arithmetic action is E(y^x). In C158, J b=b X M and B b=b W M. The first J on B gives X W M M, or E(J^\[x²](n)), followed by x−1 J steps. In C159, J b=X b M and B b=W b M. The first J on B gives B^\[x](n) where each B costs x J steps and one E. Then take x−1 J steps. This is a difference of x−1 full levels despite the identical arithmetic action.

In all cases the last numeral or list is applied to M unless the consumer in the table says otherwise.

## How the cuts work

Use the height comparisons of [notes 55](55-shifts.md) and [61](61-list-clocks.md). A first-round gap exceeding all fixed powers persists through any common number of rounds whose heights lie between x−2 and O(x³). An additional ordinary power at the end cannot bridge it. For fixed exponents y ↦ n^(y^x) the same height estimate works after spending two levels to exceed x from n. In detail once y≥x² an upper tower state above y^(2x) preserves that lead since y^(2x)>2x y^x. From n the first step is at least x, and two additional upper steps starting above x suffice for the initial reserve. This also handles changing bases bounded by x. When x^n is a clock, use a lead above the 2nth power against it, obtained from any earlier gap of many tower levels. All the x^n comparisons below have that gap.

For a direct guide to the insertions, count levels at the **first** full round. The fixed T map costs n. The three starts from I in order G566,564,563 are T(n), T(n)^n and T(2n−1). G566 next uses height n T(n)^n, equal to the next G564 height. The terminal nth power breaks that tie. In every subsequent round if the two current values are y^n and y, their heights agree again. This last identity matters for the odd outputs too.

The Zₙ clock of C142 starts with n+1 squared powers, between T(n)^n and T(2n−1). C53 costs 2n−1 powers of E(y^n), above T(2n−1) and below G481's 3n−1. Next come the moving list of length n with n²+n−2 levels, C143 with n²+2n−2, G483 with 2n², C144 with 2n²+4n−2, then n³+2n²−2 and 2n³+3n−2 from the interpreter. G489 starts with 2nP−2, above fixed T from P and below the moving list from P. At seed P, C158 with x²+x levels beats the x²+x−2 moving list even with its seed P since the first E(n^P) reaches Q. G487 has (P+1)nP−2 levels, below the cubic from P. At seed Q the 2x−1, x²+2x−1, 2x² counts of C157,159 and the old fixed double list keep that order. In comparing these three remember that Q is itself the first paired result, as is P in C158.

For the terminal costs compare the powers directly. With the same numerical state v, n^(v^n)<n^(v^s)<E(E(v))<E(E(nv)). G386 and G472 agree on the last expression at even budgets since P^v=E(v)^n. At odd budgets G472 starts the list at P instead of n, already beating an nth power after two steps. Both lose to multiplying the list length by n. For lengths multiplied by n² or clocks n²,P,n^s use the same comparison and the spare rounds argument of [note 58](58-clocks.md). Increasing the seed to P buys a full advantage over the earlier start 1 even with one more round from 1, since T(1)=P and the moving map from P beats T(P).

## Two longer returns

C147 starts with K M. From X=Cₓ the update a ↦ a (M (R a)) gives W=R(x)^\[nx]. The next update starts with X followed by n copies of W and nx−1 copies of X. From a current numerical y, a pair of W operands gives U(x,(y+1)nx−1,x). Indeed W^\[y] W is that many operands plus one. An odd leftover W followed by X gives U(x,ynx,x). The other X operands are ordinary powers. Hence the number of nested tower rounds, counting an odd W with its X as one more round, is p(p−1)+1 on even inputs including the terminal list and p(p+1) on odd inputs. These place both branches between the 2n and half-square clocks. The next even input gets an extra round. All the rounds dominate one tower of height y and fit below one of polynomial height in y after allowing the seed and suffix. Thus a spare round at these growing clocks buys the required lead, as in note 58.

C145 starts with K M too. From X the odd state W=J^\[x] has J b=X b X, arithmetic Z(y)=x^(y^x). Put B b=W b W. Then J B=B^\[x] X. The first B gives J^\[q] with q=x Z^\[x](x). Each further B replaces q by x Z^\[xq+x−1](x). Indeed J acting on J^\[q] gives Z^\[xq](x). Finally W B has index Z^\[xq+x−2](x). We have built a loop of x tower rounds in a **single pair**. This outruns any fixed number of such loops, including C114 in [note 77](77-powers.md), but loses to the n−2 iterations in G482. To see the latter comparison write Y(j)=J₀^\[j](1) with J₀ from note 77. A tower round from q≥x has at most O(q²) levels. Starting above q⁸ pays for that and preserves an eighth-power lead, also if the tower base is x. Thus Y(y) with y>x⁸ wins over a whole pair at x with the same reserve, by spending two calls on reaching the initial reserve and pairing the remaining x+1 rounds. One initial Y(n) buys the reserve over n, leaving more than p+2 calls. For the lower comparison the pair from x dominates Y(x−3) for large x by the same height argument with the first Z tower buying the reserve. A fixed number of pairs absorbs the fixed nesting in C114. The even terminal J^\[x](n) beats the previous E(x) and loses to the next completed pair.

All these list tails increase, allowing for changes of parity. For even-to-odd transitions the new terminal list beats the numerical power or the paired return completes a longer list. In the other direction either a full round is added or the state and bases increase with the same number of rounds. A terminal list with n copies of the block can cost more than one paired return at the *same* input for a fixed list. At consecutive inputs the state at the new input exceeds the old state by more than n² after the first growing height gap, by the shifted argument of note 61. On odd inputs G564 appends n y^n copies against G566’s y^n, so the tie in the intermediate clocks creates no record equality.

Run `python3 records37.py` and `python3 -m unittest test_transport37` on goblin. The list recognizer covers the generated table. The other expansions and cuts are mathematical arguments.
