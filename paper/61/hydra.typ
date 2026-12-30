// Compile in paper/61. See README.md for the source archive and replay.
#let ink = rgb("#182c43")
#let accent = rgb("#135799")
#let rust = rgb("#9e3d22")
#let muted = rgb("#435967")
#let hair = rgb("#afc3c6")
#let wash = rgb("#edf4fb")
#let mono = "DejaVu Sans Mono"
#let project = "https://github.com/rain-1/church-growth/"
#let ref = project+"blob/710c2792db3fd38f295f2fa2a365dfc5f877da0a/"
#let src(file, body) = link(ref+file, body)
#let tag(body) = text(font:"Libertinus Serif",size:9pt,weight:"bold",tracking:.7pt,fill:accent,body)
#let thm(body) = block(width:100%,inset:(left:12pt,top:4pt,bottom:4pt),stroke:(left:1.55pt+accent),above:11pt,below:11pt)[#set par(justify:false);#body]
#let fig(name,alt,number,body) = block(above:10pt,below:11pt)[
 #image(name+".pdf",width:100%,alt:alt)
 #v(3pt)
 #set text(size:10pt,fill:muted)
 #set par(justify:false,leading:.47em)
 #text(weight:"bold",fill:accent)[Figure #number.] #body
]
#let secondary(body)=block(above:8pt,below:8pt)[#set text(size:10.3pt,fill:muted);#set par(leading:.5em,justify:false);#body]
#let panel(body)=block(width:100%,fill:wash,above:9pt,below:9pt,inset:9pt)[#set par(justify:false,leading:.48em);#body]
#let q=box(width:5pt,height:5pt,stroke:.65pt+accent)
#let ar = $arrow.r^ast$

#let stamp = [Church Growth project #h(5pt) · #h(5pt) Working paper 03 #h(5pt) · #h(5pt) December 2026]
#set document(title:"The 61-bit hydra", author:"Church Growth project",date:none,
  description:"A two-copy lambda program, a finite hierarchy at input two and strategy-independent bounds on normalization.")
#set page(paper:"us-letter",margin:(x:80pt,top:64pt,bottom:60pt),
 header:context {if counter(page).get().first()>1 [
  #set text(size:9pt,fill:muted)
  #smallcaps[Church Growth]#h(1fr)#emph[The 61-bit hydra]
  #v(-5.4pt)
  #line(length:100%,stroke:.5pt+hair)
 ]},
 footer:context [
  #line(length:100%,stroke:.5pt+hair)
  #v(-5pt)
  #text(size:9pt,fill:muted)[Working paper 03 #h(6pt) · #h(6pt) December 2026]#h(1fr)#text(size:9.5pt,fill:accent,weight:"bold")[#counter(page).display("1")]
 ])
#set text(font:"Libertinus Serif",size:12pt,fill:ink,lang:"en")
#set par(justify:true,leading:.68em,spacing:.94em)
#show math.equation.where(block:true): set block(above:7.5pt,below:7.5pt)
#show raw: set text(font:mono,size:8.6pt,fill:ink)
#show link: set text(fill:accent)
#show heading.where(level:1): it => block(above:0pt,below:12pt)[#text(size:21pt,weight:"bold",fill:ink,it.body)]
#show heading.where(level:2): it => block(above:13pt,below:8pt)[#text(size:14.5pt,weight:"bold",fill:accent,it.body)]
#set table(stroke:none,inset:(x:6pt,y:4pt))
#let rule = table.hline(stroke:.5pt+hair)
#let bar = table.hline(stroke:.7pt+accent)

#let bits = "0001010101011000000000010101010110111101111011101101010101010"
#let bh = $upright("BH")$
#let bb = $cal(B)$
#let code(path, name) = src(path)[#text(font:mono,size:8.7pt,name)]
#let proof(name, body) = secondary[*Proof files.* #name #h(4pt) #body]
#let br = "OrdinalBridge/Bridge/"
#let arx = $≽$
#let pat = "https://docs.google.com/document/d/1xlzaEQGarqnCocf4R2UWfqE3ck8YF_P32CmYxGXLhAI/export?format=pdf#page=26"
#tag[COMPUTABILITY   /   PROOF THEORY]
#v(13pt)
#text(size:35pt,weight:"bold")[The 61-bit hydra]
#v(1pt)
#text(size:18pt,fill:accent)[How two copies build a fast-growing hierarchy]
#v(8pt)
#text(size:11pt,fill:muted)[#stamp]
#v(6pt)
#line(length:100%,stroke:.7pt+hair)

*Abstract.* Patcail asked whether a lambda program that copies its first argument twice can support the growth seen with three copies. We prove that it normalizes on every Church numeral. On input two its output index exceeds $F_16(239)$ in the finite hierarchy defined below. On input seven every sequence of ordinary β-contractions reaching a normal form is longer than 823,543 iterations of the Bachmann–Howard row starting at 823,543. The ordinal and its branch rule are specified in the paper. We explain the tree invariant behind termination, derive both bounds, and give Lean proofs with an independent check. A consequence, using a theorem of Buchholz and Wainer, is that Peano arithmetic cannot prove that the program normalizes on infinitely many inputs.

== 1. The question on the last page

At the end of #link(pat)[#emph[Lambda Calculus Hydra Proof]] [1], Patcail removes one copy from a program that already produces enormous numerals. We write $P$ for Patcail's $E_2$. Application associates to the left.
$ H &= lambda g a b y. y thin g thin g thin a thin b thin y, \
 P &= lambda m. m thin H thin m thin m thin m thin m. $
#panel[#align(center)[#text(font:mono,size:10.4pt,bits)]]

The first thing to notice is the last $y$. Control passes to $y$, but $y$ also remains on the list of arguments. When computation returns to that position it can find a copy of earlier work still waiting. What stops that work from being copied forever?

The second question is how much growth this copying can buy. At input two we can already see the mechanism. One use of $H$ creates a string of operators. Another turns each operator into many applications of the #emph[previous] level. The higher levels eventually become rich enough to copy whole ordinal expressions, including their unfinished branches.

#secondary[This paper studies a function supplied with a Church numeral. The #src("REVIEW-61-82.md")[closed 61-bit Busy Beaver witness] is a different program. All source lengths use Tromp's binary lambda calculus [2].]

#pagebreak()
= 2. Three measurements of the same run

Let $C_n=lambda f x.f^([n])(x)$, where brackets denote iteration starting with $f^([0])(x)=x$. Write $ar$ for zero or more capture-avoiding β-contractions, including under lambdas. A full normal form contains no redex anywhere. We identify bound-variable renamings and do not use η. By confluence a normal form, if reached, is unique. Full leftmost outermost reduction finds it whenever it exists.

In binary lambda calculus an abstraction starts with `00` and an application with `01`. A variable bound by the $i$th enclosing lambda costs $i$ ones followed by zero. In one-based notation $H$ has body `1 4 4 3 2 1`. Its four binders cost eight bits, the five applications ten and the variables 21. The outer binder, five applications and five uses of $m$ cost another 22. Thus $|P|=61$. The operand $C_n$ is supplied separately.

#thm[*Theorem 1 (readout).* $P thin C_0 ar I=lambda x.x$. For every $n>=1$ the result is a literal numeral $C_(p(n))$, where
$ p(n)=n^(n^(s(n))), quad |C_(p(n))|=5p(n)+6. $
Here $s(n)$ counts applications saved by the tree machine in Section 3.]

A third number, $L(n)$, is the #emph[shortest] length of any normalizing sequence of ordinary, single-redex β-contractions. The save count, the index and this minimum length measure different features of the computation. A lower bound on $L$ covers all successful strategies. We make no claim that every strategy terminates.

== A guide to the bounds

#align(center)[#set text(size:10.7pt)
#table(columns:(auto,1fr,auto),align:left,inset:(x:6pt,y:6pt),bar,
 [*Input*],[*Conclusion*],[*Section*],rule,
 [$0,1$],[Identity, then $C_1$. They differ without η.],[3],
 [$n>=2$],[A strict lower estimate from the initial labels alone.],[4],
 [$n>=2$],[$p(n)> F_N(N)$ for $N=n^(n^n)$.],[7–9],
 [$n=2$],[$p(2)> F_16(239)$.],[9],
 [$n>=7$],[$s(n)> F_(B_(n-5)+1)(n^n-1)$.],[10–13],
 [$n>=7$],[$L(n)> F_(B_(n-5)+1)(n^n)$.],[14],bar)]

Here $F_0(x)=x+1$ and $F_(a+1)(x)=F_a^([x])(x)$. These two equations suffice through Section 9. The subscript $B_i+1$ means the ordinal successor of $B_i$. The difference between that successor and $B_(i+1)$ matters.

#pagebreak()
= 3. A tree with a memory

Fix the input and put $M=C_n$, $X_0=M$, $X_(i+1)=H X_i$. The first iteration gives $P M ar X_n M M M$. Regard the $X_i$ as atoms. Represent $U V$ by adding $U$ as the #emph[last child] of the root of $V$. Thus a node $i[T_1,dots.h,T_r]$ stands for $T_r (dots.h (T_1 X_i))$. The active leaf lies at the end of the last-child path. Its arguments are the residual ancestors, starting at its parent.

#fig("move","The previous path Y,B,A ends in i plus one. The new path continues through two i nodes to a copy of the residual Y with its waiting child W.",1)[A positive move, with the root at left. The old $Y$ retains its active branch. The copy of $Y$ brings along earlier children such as $W$, leaving out the old active branch.]

*Positive.* $X_(i+1) A B Y ar Y X_i X_i A B Y$. As a tree, replace the leaf by two nodes labelled $i$ and then a copy of the third residual ancestor. Keep any later arguments unchanged.

*Zero.* $M A B ar A^([n])B$. The parent without the active leaf becomes $n$ sibling copies at the grandparent.

*Save.* At $M A$ with no further argument, keep the application of $M$ outside and continue in $A$. At $M$ alone, stop. The initial tree has zero labels at depths zero, one and two. The rules preserve this property, so every positive head has its three arguments. Sections 5 and 6 explain why play ends.

== Restoring the saved applications

Induction on a completed run with $s$ saves gives $M^([s])M$. For positive $a,b$, $C_a C_b ar C_(b^a)$ by iterating the operation of taking a $b$-fold power. Each saved $M$ therefore sends the inner index $z$ to $z^n$. Starting at $n$ gives Theorem 1. Each numeral contributes two binders, a final variable of cost two, and five bits per application of the iterator.

At zero one obtains $C_0 C_0 C_0 C_0 ar C_0 C_0 ar I$. At one all remaining zero steps use one copy and there is one save, giving $C_1$.

#proof(code("Church/Evaluation.lean","Run.reduces, Run.answer"))[#code("Church/Saturation.lean","Saturation") · #code("Church/Beta.lean","Beta.linear_zero")]

#pagebreak()
= 4. A price for every label

Can we estimate the answer before the tree has even moved? Suppose we interpret every application as Church exponentiation. The missing ingredient is a value for $X_i$ at a positive label. The expansion rule itself tells us what to choose.

#thm[*Theorem 2.* For $n>=2$ put
$ r_0=n, quad r_(i+1)=r_i^(r_i^n), quad v(X_i)=r_i, quad v(A B)=v(B)^(v(A)). $
Every completed run on $T$ with $s$ saves satisfies $v(T)<=n^(n^s)$. On the starting tree this gives the strict estimate $p(n)> n^(n^(n^(r_n)))$.]

*Proof of the estimate.* Every value is at least $n$. Regard a positive step as replacing the head $X_(i+1)$ by $Y X_i X_i$ while retaining all operands. Their respective values are
$ r_i^(r_i^n) quad "and" quad r_i^(r_i^(v(Y))). $
The first is the minimum possible value of the second, attained at $Y=M$. If $Y$ is compound the inequality is strict. Every remaining application preserves strictness because its base is at least two.

The zero step preserves the value since $v(A^([j])B)=v(B)^(v(A)^j)$. Restoring a saved outer $M$ raises the inner value to power $n$. Induction from the terminal $M$ proves the weak inequality for any run. The same proof works with any number of copies, inserting one power of $r_i$ per copy. #q

== Where the strict gain first becomes visible

A pair of steps replaces $X_(i+1) A B M$ by $X_i U_i A B M$, where $U_i=X_i^([n-1]) X_i$. Starting from $X_n M M M$, three such pairs give
$ X_(n-3) U_(n-3) U_(n-2) U_(n-1) M M M. $
For $n>=4$ the head is still positive and its third argument is compound. At two, Lean checks a prefix of at most 179 transitions for a strict step. At three, a symbolic argument compresses $3^27$ repetitions. Appendix A gives that argument.

For input two, $r_1=16$ and $r_2=16^256=2^1024$. So we already have
$ p(2)> 2^(2^(2^(2^1024))). $
The next estimate at two will come from counting the #emph[levels] of a recursion.

#proof(code("Church/HydraFloor.lean","HydraFloor"))[See #emph[run_bound], #emph[strict_step], #emph[strict_all] and #emph[strict_two].]

#pagebreak()
= 5. Why the copying stops

Every $r_i$ in Section 4 is finite. That fact cannot prove termination. The quantity $v$ increases during play. To rule out an infinite run we instead simulate every move by a nonempty sequence in a well-founded game on labelled trees.

== The comparison game

Labels are natural numbers. The game permits pruning children, lowering labels and contracting an only child into a parent whose label is no greater, retaining the parent's label. A terminal zero can repeat its residual parent as any finite number of siblings. The difficult move is the following one.

#thm[*Copy rule.* At a last leaf $j+1$, find its nearest ancestor of label at most $j$. Remove the active child of that ancestor to obtain $U$. The intervening path consists of frames of label greater than $j$, including their earlier children. Form a context $C$ by putting that path under $U$ with its root changed to $j$. Replace the leaf by $C^([k])(0)$ for any finite $k$. The original ancestors stay in place.]

The rule can copy a great deal more than the lambda machine ever needs. Its decisive feature is the #emph[nearest] lower ancestor. No choice of a more distant ancestor is permitted.

== Why every play is finite

Call a position safe when it is accessible, meaning all of its immediate successors are safe. The proof uses an auxiliary permission. If the leaf $j+1$ has no lower ancestor anywhere, it may be replaced by a safe tree of root at most $j$. Define the test for the replacement using only smaller such permissions. This recursion is legitimate because a root never rises. Call a tree strong when every relabelling of its root is safe.

The attachment lemma says that a safe tree $T$ can be attached as last child of any strong $U$. Induct first on the accessibility of $T$, then on the size and labels of the residual tree. A move inside $T$ uses the first induction. Trimming $U$ uses the second. Deleting the child leaves $U$. For a repetition, remove the terminal zero in the child and use the smaller child repeatedly.

The key case is when $U$ itself becomes the nearest lower ancestor. Within the child alone the special permission now applies. First insert zero. By the induction hypothesis the resulting child can be attached to $U$ relabelled $j$. This makes $C(0)$ a safe replacement at the original special position. Repeat to obtain every $C^([k])(0)$, then attach to the original $U$. Structural induction now proves every tree strong.

#proof(code("Church/Game.lean","Game"))[The full accessibility induction, including contraction and the auxiliary cutoff, is in #code("Church/GameWF.lean","GameWF").]

#pagebreak()
= 6. Protecting a buried branch

A copied ancestor can contain a waiting branch whose cost only becomes apparent much later. Recomputing every descendant's label at each move would make the simulation hard to justify. Three numbers per node suffice.

Let $h$ bound the initial labels. At a node of label $i$ keep a triple $s$ satisfying
$ 10 i <= s_0 <= s_2 <= s_1 <= s_0+3. $
For parent $p$ and child $s$ require $s_1 <= p_0+3$ and $s>=R(p)$ coordinatewise, where subtraction stops at zero and
$ R(p)=(p_1-4,p_2-1,p_0-1). $
Initially all coordinates can be $10h$. A useful way to discover the invariant is to follow one coordinate down three edges.

#fig("field","Starting at coordinate zero, the obligation moves to slots two, one and zero with losses one, one and four.",2)[Each arrow traces a lower bound passed from a parent to its child. Subtraction stops at zero. A child may hold more than the minimum.]

Write $[d]=(d,d,d)$ and $or$ for coordinatewise maximum. Then $R$ commutes with maximum, preserves the ordering and spread of the three slots, and $R^([3])(p)$ subtracts six from every coordinate. These identities explain the constants in the repair.

== The local repair

Suppose a leaf $i+1$ has residual ancestors $A,B,Y$ with triples $a,b,w$, nearest first. The two new $i$ links and the copy of $Y$ receive
$ x &= R(a) or [w_0-6], quad y=R^([2])(a) or [w_0-3], \
 w' &= [w_0]. $
The lower inequalities on the last edge hold because $a_1<=b_0+3<=w_0+6$. For the reverse inequalities use $w_0<=b_2+1<=a_1+2<=a_0+5$. Both new links cover $10i$, since $a_0>=10(i+1)-3$. Most importantly $w'<=w$ and $w'_0=w_0$. Every earlier child of $Y$ still fits, without a change anywhere in its subtree.

To implement a repair one must also reach far enough up the tree when copying. The strict inequalities $x_0<a_0,b_0$ give precisely that margin. Appendix B shows how a second label at each node preserves the margin through repeated decrements.

#proof(code("Church/Prices.lean","Prices"))[#code("Church/Fitting.lean","Fits.flatten") · #code("Church/Two.lean","Two.ends, Two.total, Two.linear")]

#pagebreak()
= 7. How an argument pays for repetition

Fix $n>=2$. Define $nu(V)$ to be the save count on $V M M M$. Three seeds put every positive label at sufficient depth, so the count exists for every $V$. If two trees with completed runs save $j$ and $k$ respectively, their application saves $k+n^j$ by induction on the first run. Consequently
$ nu(M)=n^n, quad nu(V M)=n^(nu(V)). $
Write $A arx B$ when we have a comparison by the permitted edits below. In any surrounding application context a run on the left gives a run on the right with no more saves.

== Deletion and the extra save

We may lower labels or delete operator subtrees, replacing $U V$ by $V$. For deletion the save count falls strictly. To see the key point, compare numbers of atoms in two embedded plays. A repetition at $M A B$ changes that number by $(n-1)|A|_"atoms"-1$. A positive move changes it by $|Y|_"atoms"+1$. Both are nonnegative, and matched moves add at least as much on the larger side.

When the active head has been dropped, advance only the larger play, retaining a matched copy if needed. If a positive head was lowered to zero, its expansion still contains a place for that zero. Matched saves keep the mass gap. A save on the larger side alone already gives strictness by the weak comparison. A strict mass gap cannot persist to a bare atom. In particular,
$ nu(T V)>=nu(V)+1. $
At $n=2$ we have $nu(M)=4$ and $nu(M M)=16$. The extra application can be worth much more than one.

#thm[*Lemma 3 (fan).* Put $S=X_1$. For $1<=t<=n^(nu(Y))$,
$ S A B Y arx (A^([t]) B) Y. $]

*Proof.* Expand to $Y M M A B Y$. Replay the observation of $Y$ with its last seed replaced by $A$. As long as appended children remain, the active path is unchanged. Whenever the root is copied, trim $A$ back to $M$ in the copy alone. At a save, leave an outside $M$ and continue inside it. Thus $Y M M A arx M^([nu(Y)]) A$. Applying this last expression to $B$ gives $A^([n^(nu(Y))])B$ by Church iteration. Prune excess copies. #q

#proof(code("Church/Embedding.lean","Run.pruneStrict"))[#code("Church/Fan.lean","fan_two") · #code("Church/Transport.lean","Run.basicProjection")]

#pagebreak()
= 8. A hierarchy built from one label

Only $S=X_1$ and $M$ are needed from now through Section 9. Two uses of Lemma 3 will have different budgets. With a variable $B$ in the third slot we get as many as $n^(nu(B))$ repetitions. With the constant $M$ there, we always get $N=n^(n^n)$. This distinction is the source of the recursion.

Define blocks and functions, keeping $n$ fixed.
$ V_0 &= M, & V_(i+1) &= S S V_i, \
 f_0(x) &= x+1, & f_(i+1)(x) &= f_i^([1+(N-1)n^x])(x). $

#thm[*Theorem 4 (finite iteration).* For every $i$ and every raw tree $B$,
$ 2<=x<=nu(B) quad ==> quad f_i(x)<=nu(V_i B). $]

*Proof.* At level zero delete the extra operator $M$ and use strictness. At the next level begin with the full observation of $V_(i+1)B$. It has the form
$ S S V_i B M M M arx (S^([t]) V_i) B M M M, quad t=n^x. $
The first fan may ask for $t$ copies because $x<=nu(B)$. Write $A_j=S^([j])V_i$. Keep the last two observing arguments implicit. For any residual operand $D$ we have
$ A_(j+1) D M = S A_j D M arx (A_j^([N]) D) M \
 arx A_j (V_i^([N-1]) D) M. $
This time the third operand is $M$. Retain the first copy of $A_j$ intact. In every other copy erase all $j$ leading applications of $S$. We have reduced the number of layers by one and left $N-1$ applications of $V_i$ in the argument.

Repeat $t$ times. The head $A_0$ supplies one last $V_i$. Restoring the other two arguments gives the observation of
$ V_i^([1+(N-1)t]) B. $
The induction hypothesis applies repeatedly. After each call the bound just obtained is a valid request for the next. All rows advance their input, by induction from $f_0$, so no request falls below two. This yields exactly the claimed iterate. #q

#panel[*Two different statements.* The identity $S A B M ar (A^([N]) B) M$ follows by β-reduction. The deletion of $S$ in the other copies is an inequality. The actual program is free to do more work than the hierarchy we extract.]

#proof(code("Church/HydraIteration.lean","HydraIteration"))[See #emph[unwind], #emph[project_block] and #emph[realizes].]

#pagebreak()
= 9. Why input two reaches row sixteen

Lower $X_n$ to $X_2$ in the starting tree. One positive step and one zero step give $(S^([n]) S)M M M$. Keep two leading copies of $S$. Applying the fan at $S(S S) M M$ now gives
$ X_n M M M arx S(S S) M M M arx V_N M M. $
Append two more seeds on both sides. Since one appended $M$ changes a completed save count $j$ to $n^j$, the left now saves $n^(n^s)=p(n)$ times. The right is the observation of $V_N M$. Theorem 4 proves
$ p(n)>=nu(V_N M)>= f_N(n^n). $

#thm[*Theorem 5.* For $n>=2$ and $N=n^(n^n)$, $p(n)> F_N(N)$. At input two,
$ p(2)>= f_16(4)> F_16(239). $]

*Proof.* Recall $F_0(x)=x+1$ and $F_(i+1)(x)=F_i^([x])(x)$. Thus $F_1(x)=2x$, $F_2(x)=x 2^x$, and $F_3$ applies this last operation $x$ times. For $y>=x>=2$, $f_i(y)>=F_i(x)$ by induction, since $1+(N-1)n^y>=x$ and surplus calls only increase the result.

Let $d=1+(N-1)N$. The expression $f_N(n^n)$ makes $d$ calls at level $N-1$. The first increases $n^n$ by at least $d$ because $N>=4$ and each of the $d$ calls inside it advances by at least one. For any $2<=x<=d-2$, compare the next $x$ calls with $F_(N-1)^([x])(x)$. There is still a call left for strictness. Take $x=N$ or, when $n=2$, $x=239$. #q

#fig("calls","One of 241 calls raises the input from four to at least 245. The next 239 simulate row fifteen on 239. At least one call remains.",3)[At two we have $N=16$ and $d=241$. This is a count of simulated function calls. The program itself contains no counter initialized to 241.]

With our fundamental sequence $omega[x]=x$, the diagonal $F_N(N)$ is $F_omega(N)$, an Ackermann-scale function. The inequality uses the program's own value of $N$. The exact numerical output remains unknown in any practical notation.

#proof(code("Church/HydraIteration.lean","HydraIteration"))[See #emph[launch], #emph[diagonal] and #emph[input_two_finite].]

#pagebreak()
= 10. When a row has no predecessor

The finite construction uses only labels zero and one after its opening. Higher labels let the machine encode instructions for taking limits. We first specify the hierarchy being simulated. A different choice of sequences at limits can change the value even at input seven.

== Ordinal notation

Use finite lists of principals $D_i a$, where $i$ is a natural number and $a$ is another such list. Zero is the empty list and $1=D_0 0$. Compare principals by index and then argument, and lists lexicographically with a proper prefix smaller. A legal list is nonincreasing, has legal arguments and passes a support test. Let $G_j$ take unions over lists, with
$ G_j(D_i a)=cases(emptyset & "if " i<j, {a} union G_j(a) & "if " i>=j). $
For each $D_i a$ require every element of $G_i(a)$ to be strictly below $a$. This rules out a hidden large subexpression that would invalidate the comparison by syntax.

For the interpretation [3], take $Omega_0=1$, and $Omega_i$ the initial ordinal of $aleph_i$ for $0<i<=omega$. Begin with all ordinals below $Omega_i$, close under ordinal addition, and allow $psi_j(xi)$ for generated $xi<alpha$ and $j<=omega$. The least ordinal omitted is $psi_i(alpha)$. Interpret $D_i$ by this function and lists by ordinal sums. The legal notation below $D_1 0$ is order-isomorphic to the ordinals below $bb=psi_0(Omega_omega)$.

== The numerical rule

At a limit $a$ set $F_a(x)=F_(a[x])(x)$ for $x>=2$. Follow last summands to a terminal principal, preserving all earlier summands. A terminal $1$ in a parent $D_v(b+1)$ calls for $x$ copies of $D_v b$ in place of that parent.

For a terminal $D_(u+1)0$, find the nearest enclosing $D_v$ with $v<=u$. Write this part as $D_v C[D_(u+1)0]$, with $C$ the intervening expression with a hole. Use
$ z_0=1, quad z_(j+1)=D_u C[z_j], quad (D_v C[D_(u+1)0])[x]=D_v C[z_x]. $
Here the number of substitutions depends on $x$. This modifies the collapse rule of Buchholz [3, Section 3, case 4(ii)]. The resulting branches are legal, smaller than their parent, strictly increasing and cofinal. Together with the zero and successor equations in Section 2 they fix our convention.

#proof(code("Church/Buchholz.lean","Buchholz"))[#code(br+"Exact.lean","notationIso") · #code(br+"Rows.lean","row_limit") · #code(br+"Collapse.lean","Collapse")]

#pagebreak()
= 11. Compiling a limit into a tree

For each $i>=1$ put $B_i=D_0 D_i 0$. Its branch is particularly simple. Here the context $C$ of Section 10 is empty, so $B_i[x]=D_0 D_(i-1)^([x])1$. General terms require copying everything around the hole, including waiting summands.

#thm[*Lemma 6 (simulation).* Each legal countable notation $a$ has tree codes $Q$ such that, for every raw $V$ and $2<=x<=nu(V)$,
$ nu(Q V)>=F_a(x). $
The statement holds simultaneously for all permitted widths of a code.]

Fix a ceiling $R$ at least as large as every index in the notation. Place a spare leaf $S$ last at each structural node. A list has label one and the codes of its summands precede the spare. Encode $D_v b$ by a path of five copies of each label from $v+1$ to $R+1$. The first run may be longer. At the end put the summands of $b$ before the spare. A single unit principal can also be encoded by a one with just a spare.

#fig("stairs","List root followed by five ones, five twos, five threes and a final five threes. The final node labelled two anchors the copy of the context.",4)[The code of $B_2$ with ceiling two. To create a $D_1$ from the terminal $D_2$, a place to start at raw label two is needed. The last node labelled two in the outer path supplies it.]

*Proof outline.* Induct on the notation. At zero use the extra save from Section 7. At a successor $b+1$, trim the final unit to a one with a spare. A fan on the spare produces $x+1$ ones. Keep one spare and lower $x$ to zero. With $Q'$ coding $b$, this produces $(M^([x])Q') V ar (Q')^([n^x])V$. Keep $x$ calls and use the previously achieved bound as the next request.

At a limit, the edits in Appendix C produce a code for $a[x]$ with the operand $V$ intact. Apply induction at the same request. The new path may be longer than the old one. This is why the induction ranges over all code widths. #q

#proof(code("Church/Finite.lean","Finite.realizes"))[#code("Church/Edits.lean","Edits") · #code("Church/Carry.lean","Carry") · #code("Church/Split.lean","Split")]

#pagebreak()
= 12. How the input selects an ordinal

For $n>=7$, let $i=n-5$, $m=n^n$ and $f=F_(B_i)$. A tree for $B_i$ needs a list root, $5(i+1)$ nodes for the first principal and five for the last. How can the four-node starting tree supply that much structure?

== Turn siblings into a path

Put $l=n-4$. Expand the positive head three times, discarding the copied ancestor on the first two moves. Starting at depth three the resulting path reads
$ n-1, quad n-2, quad n-3, quad n-3, quad 0. $
The zero repeats its parent $n$ times. A fan on the last of these children can leave two copies of the parent at depth five, one with a surviving child and the other trimmed to a bare $S$. Use the latter as a fan to make $k=n-2$ branches. Their paying operand is $M$. Lower and trim the result to
$ l[U,dots.h,U], quad U=(l+1)[(l+1)[l+1]], $
with $k$ copies of $U$. Expand the last leaf of the last branch. Its third ancestor carries the other branches. Keep these in the new copy alone. Two surviving ancestors and two inserted links, lowered to $l$, separate the old root from its copy. Each branch thus moves the root forward five edges. Altogether we obtain $1+5k$ consecutive nodes at or above $l$.

The inequality $1+5k >= 1+5(i+2)+2$ leaves room for the list root, both principals and two nodes at the end. At input seven we have 26 nodes and need 23. Lower the labels to the code of $B_i$, whose largest raw label is $i+1=l$. Use the return procedure in Appendix C to restore spares. At the last fan attach one full principal, one spare and $n$ extra zero leaves at the list root. This gives the observation of $Z=M^([n])Q$, where $Q$ is the completed list code.

#thm[*Lemma 7 (the available calls).* For every $2<=x<=m$,
$ f^([m])(x)<=n^s, quad s=s(n). $]

*Proof.* The projection gives $nu(Z)<=s$. Appending $M$ gives $nu(Z M)<=n^s$. By the iteration identity $Z M ar Q^([m])M$. The initial credit is $nu(M)=m$. Apply Lemma 6 once for each of the $m$ calls. #q

#proof(code("Church/Launch.lean","launch61"))[#code("Church/Bounds.lean","Finite.lower") · #code("Church/Transport.lean","creditClock")]

#pagebreak()
= 13. One call pays for the readout

The inequality of Lemma 7 applies even at the largest affordable request. Setting $x=m$ yields
$ F_(B_i+1)(m)=f^([m])(m)<=n^s. $
There are two exponentiations in $p(n)=n^(n^s)$. The preceding line has already removed one. Can we remove the second and still retain a full successor row?

== The smaller notation pays

A comparison of ordinal names alone would be insufficient. For example $F_omega(4)=F_4(4)$ despite $4<omega$. Use the following charge on finite lists, with $D_j b+t$ denoting a principal followed by the tail $t$.
$ h(0) &= 0, & h(D_j b+t) &= 1+max(h(b),h(t)), \
 c(0) &= 1, & c(D_j b+t) &= max(h(b),c(b),1+c(t)). $
For legal countable $d<a$, one has $F_d(x)<F_a(x)$ whenever $x>=max(2,c(d))$. The key lemma at a limit is $d<a[x]$. Matching one repeated summand consumes one unit of the list allowance. At a collapse, each comparison that reaches the next hole descends into a proper subargument, decreasing $h$. The support test from Section 10 ensures the exposed argument stays below the cutoff. Induction on $a$ now proves the numerical inequality. At a successor the first iterate suffices for a weak comparison and the second makes it strict.

#thm[*Theorem 8 (saved applications).* If $n>=7$, $m=n^n$ and $i=n-5$, then
$ F_(B_i+1)(m-1)<s(n). $]

*Proof.* Take $y=f^([m-1])(m-1)$. Since $y>=m-1>=n$, the charge three of $B_1+1$ is easily affordable. Also $B_1+1<B_i$. The row $F_(B_1)$ dominates $2^z$ for $z>=3$ by comparison with the finite row two. Thus
$ n^y <= y^y < 2^(y dot y) <= 2^(2^y) <= F_(B_1+1)(y)<f(y)<=n^s. $
Here $y^2<=2^y$ for $y>=4$, two calls suffice for the double exponential, and the final bound is Lemma 7 at $m-1$. Cancel the base. The number $y$ is exactly $F_(B_i+1)(m-1)$. #q

#proof(code(br+"Hydra61.lean","one_call, counter"))[#code(br+"Uniform.lean","uniform_step") · #code(br+"Dominance.lean","F_strict")]

#pagebreak()
= 14. Even the shortest reduction is long

A large output alone can mislead. One β-contraction can duplicate an argument many times. Depth is more informative. Give each variable depth one, an abstraction one plus the depth of its body and an application one plus the greater of its children's depths.

Substitution increases body depth by at most the depth of the substituted argument. A single contraction can therefore at most double depth, even inside another term. Our source has depth 16, and $C_j$ has depth $j+3$. By confluence #emph[every] successful path of length $l$ ends at the same numeral. Hence
$ p(n)+3<=2^l (1+max(16,n+3)). $

#thm[*Theorem 9 (every strategy).* Let $n>=7$, $m=n^n$ and $i=n-5$. Then
$ F_(B_i+1)(m)<= n^(s(n)) < L(n). $]

*Proof.* The first inequality is Lemma 7 at $m$. Let $u=n^s$. Theorem 8 gives $s>0$, so $u>=n$. If $l<=u$, the depth bound would give
$ p(n)+3<=2^u 2^n<=4^u<=n^u=p(n), $
since $1+max(16,n+3)<=2^n$ from seven. This is impossible. #q

== Input seven in ordinary numbers

The ordinal interpretation in Lean gives
$ B_1=epsilon_0, quad B_2=psi_0(Omega_2)=psi_0(epsilon_(Omega_1+1))=bh. $
Here $bh$ is the Buchholz address for the Bachmann–Howard ordinal [3, 4]. Let $g=F_(bh)$ with our branch rule. Since $7^7=823 thin 543$, we obtain
#panel[$ s(7)&>g^([823 thin 542])(823 thin 542), \
 L(7)&>g^([823 thin 543])(823 thin 543), \
 p(7)&>=7^(g^([823 thin 543])(823 thin 543)). $]

The statements concern different quantities. A fast evaluator with sharing can avoid many ordinary syntax-tree contractions. The bound also leaves open how soon an outer lambda appears. The proof uses the depth of the #emph[full] answer.

#proof(code(br+"Hydra61.lean","index, calls, hydra"))[#code(br+"Speed.lean","length_gt") · #code(br+"Endpoint.lean","BH_eq, BH_row")]

#pagebreak()
= 15. What Peano arithmetic can certify

Every standard input has a finite normalization trace. For any one fixed input, Peano arithmetic (PA) can verify such a trace by a finite computation. The difficulty is proving that there are infinitely many successes.

#thm[*Theorem 10.* Let $R(n,t)$ assert that $t$ encodes a finite sequence of β-contractions from $P C_n$ to any full normal form. In the usual external metatheory,
$ "PA" space tack.r.not space forall N thin exists n>=N thin exists t thin R(n,t). $]

*Proof.* Use a length-prefixed list of de Bruijn terms with a path to the contracted redex at each step. Checking the initial tree, substitution, path and final absence of redexes is elementary. The path length can also be extracted by an elementary function. The trace may be very large.

Buchholz and Wainer [5, Definition 3 and Theorem 5] give the ingredient about PA. If PA proves the existence of a witness to an elementary test at every input, an elementary function of the least witness is eventually bounded by a fixed row $G_alpha$ for some $alpha<epsilon_0$. Their convention uses $x+1$ iterations and the corresponding shift of the Cantor limit rule. For its notation $d$ here,
$ G_alpha(x)+1=F_d(x+1). $
Induct on $d$. At a successor both sides now use $x+1$ calls. At a limit a last power $omega^(b+1)$ becomes $x+1$ copies of $omega^b$ in both calculations, or the same recursion takes place inside the final exponent.

If PA proved the displayed sentence, choose the least encoded pair $(n,t)$ for each $N$ and output its path length. This function would eventually be at most $G_alpha(N)$. But for $N>=max(7,c(d))$ and #emph[any] $n>=N$, the request $N+1$ fits in Lemma 7. The comparison in Section 13 and the depth proof give
$ G_alpha(N)+1=F_d(N+1)<F_(B_(n-5))(N+1)<=n^(s(n))<L(n). $
No witness can have the chosen length. This is a contradiction. #q

The argument permits a different input and reduction order for every $N$. It does not require PA to prove the growth bound or even to identify the output as a numeral.

#secondary[*Verification boundary.* #code(br+"Shift.lean","shift") and #code(br+"Speed.lean","no_selector") check the numerical part. The application of the published theorem to PA is a metamathematical argument outside Lean.]

#pagebreak()
= 16. Where does the hydra sit?

For any fixed ordinal $alpha<bb$ choose its legal notation $d$. The rows $B_i$ approach $bb$ from below [3]. In fact we have an effective threshold. Once
$ n>=max(7, "sizeOf"(d)+5), $
we have $p(n)>F_alpha(n)$. Here `sizeOf` is Lean's structural size of the notation. One can calculate the threshold without evaluating a single large row.

Now let the comparison row move with the input. Write $E(t)=F_(B_t)(t)$ for the diagonal at $t>=2$. This $E$ denotes our benchmark throughout this section. For $n>=7$ we have
#panel[$ E(n-5)<p(n)<=max_(1<=t<=n)p(t)<E(10n+2). $]
The left inequality follows from Lemma 7. In particular $p(t+5)>E(t)$ for every $t>=2$. This gives a concrete shift of five for the two-copy program in the convention of Section 10. We do not assume that different branch rules in the literature give identical values.

The right inequality uses a separate #src("reports/359b-linear.md")[tree ranking argument]. Its crucial improvement is to store a finite decrement counter in the length of a chain. This keeps the largest comparison label linear in the input. The tree argument is handwritten. Lean verifies the numerical estimate given the resulting descending chain. The bounds leave open the comparison of $p(n)$ with $E(n)$ at #emph[the same input].

== What four extra bits buy

Each application to $m$ costs four bits. The following bodies have the same outer binder $lambda m$. Height counts the initial applications of $H$ to $C_n$ for $n>0$.

#align(center)[#table(columns:(.6fr,2.1fr,1fr,1fr),align:(center,left,center,center),
 bar,[*Bits*],[*Body*],[*Height*],[*At zero*],rule,
 [61],[$m thin H thin m thin m thin m thin m$],[$n$],[$I$],
 [65],[$m thin H thin m thin m thin m thin m thin m$],[$n$],[$C_0$],
 [65],[$(m thin m) thin H thin m thin m thin m thin m$],[$n^n$],[$I$],
 [69],[$m thin (m thin H) thin m thin m thin m thin m thin m$],[$n^2$],[$C_0$],bar)]

Adding the last argument makes the result numerical even at zero. Spending the same bits at the front changes the row the program can reach. In particular the 69-bit program in the table beats $E(n)$ for every $n>=3$. None of these comparisons implies a shortest program or an optimal growth rate at a given bit budget.

#proof(code(br+"Beyond.lean","beyond61"))[#code(br+"Endpoint.lean","top_eq, diagonal69") · #code(br+"Control.lean","linear_prefix") · #src("reports/359a-race.md")[Clock comparison]]

#pagebreak()
= Appendix A. A delayed strict increase

At input three the positive head can return to a bare third argument many times. This appendix locates a strict increase for the valuation of Section 4 without running the intervening computation. Set
$ M=C_3, quad S=X_1, quad T=S S, quad q=3^(3^3)=3^27. $
For all $A,B$ there is an exact sequence of tree moves
$ S A B M arrow.r M M M A B M ar (A^([q]) B) M. $
Indeed $M M M$ acts as the numeral of index $q$. Each step preserves price because the third argument of the positive move is $M$. The equation also works with further arguments on the right.

== Make many copies of one pair

One positive expansion followed by a zero move takes $X_(i+1) A B M$ to $X_i (X_i (X_i X_i)) A B M$ at this base. Apply this twice to $X_3 M M M$. With $A=S T$ and $B=X_2(X_2 X_2)$ the result is $S A B M M M$. Let $D=A^([q-1])B$. Two applications of the exact equation give
$ S A B M M M ar A D M M M ar (T^([q])D) M M M. $
Put $b=T^([q-2])D$, $E=T b$ and $J=S^([q-1]) E$. Apply the equation twice more.
$ S S E M M M ar S J M M M ar (J^([q])M) M M. $
The resulting term has form $J Z M M$ with $Z=J^([q-1])M$ compound.

== Pass a compound argument through the copies

Peel one $S$ from the front using the same equation.
$ (S F) Z M M ar F (F^([q-1])Z) M M. $
The new argument is compound for any $F$, since $q-1>0$. Induction through all $q-1$ copies leaves
$ E Z' M M = S S b Z' M M $
with $Z'$ still compound. Now the positive head sees $Z'$ in the third position. Its next step strictly increases price. By monotonicity of the remaining run, the output strictly exceeds the starting price. #q

#secondary[The proof of #code("Church/HydraFloor.lean","strict_three") treats $q$ as a parameter of the form $d+2$. Its proof of the peeling lemma is independent of the size of $d$.]

#pagebreak()
= Appendix B. Reaching the third ancestor

Replace every raw node by a chain of two game nodes, a guard $G$ above an inner label $U$. The children hang from the inner node. In addition to the reserve conditions in Section 6, require, for a node of label $i$ and reserve $s$ with parent reserve $p$,
$ G>=U>=e s_0, quad G>=I(p,i), quad e=h+1, $
where $I(p,0)=0$ and $I(p,i)=max(0,e p_0+i-h)$ for $i>0$. Initially use $G=U=10 e h$. Put a dummy pair of the same price above the root and a final zero above that. This guarantees a lower ancestor is available.

== The cost of the new path

Keep $a,b,w,x,y,w'$ from Section 6. Write $U_Y$ for the old inner label of the third ancestor and let
$ j=e x_0, quad q'=max(j,e(w_0-3)), quad z=max(j,U_Y). $
With subtraction truncated, the following choice meets all obligations.

#align(center)[#table(columns:(1.5fr,1fr,1.35fr,1fr),align:(left,center,center,center),
 bar,[*Reserve*],[$x$],[$y$],[$w'$],rule,
 [Inner],[$j$],[$q'$],[$z$],
 [Guard],[$max(j,I(a,i))$],[$q'$],[$z$],bar)]

Indeed $a_1<=min(a_0,b_0)+3$ and $w_0<=min(a_0+5,b_0+4)$, so $x_0<min(a_0,b_0)$. Both old reserves are positive by the edge bounds from the active leaf. The gap of at least $e$ puts $j$ below the inner labels of both ancestors and below the old head guard $G_*$. The decrement gives $I(a,i)<G_*$. Also $a_2-5<=a_1-4$, so $q'>=e y_0$, and $j<=q'<=z$.

Delete the inner head. If $I(a,i)>j$, use $G_*$ to make two nodes and lower them to the new guard and $j+1$. Otherwise lower $G_*$ directly to $j+1$. Its copy now reaches $Y$ because both intervening pairs exceed $j$. When $q'>j$, the pairs at $Y$ and its parent already have labels at least $q'$ by the edge bounds. Prune, contract and lower the copy to the table.

At a deep zero delete the inner head and lower its guard to zero. Repeat the inner parent twice and trim the active copy to zero. This last zero repeats the whole pair $n$ times. A save needs only deletion. Every simulated move thus spends at least one game step. #q

#proof(code("Church/PairMove.lean","pair_move"))[#code("Church/Context.lean","Context") · #src("reports/356-reserves.md")[The local inequalities]]

#pagebreak()
= Appendix C. How to copy a context

In $Q V$ the list root has depth one. Remove its spare. At each subsequent node on the descent, fan on its spare to leave $x+4$ copies lacking that spare. Continue on the last copy. At depth two the payment comes from $V$. Deeper down the paying ancestor has at least $x+3$ earlier children. Either suffices since $2^max(4,x)>=x+4$.

*Returning.* Given a spare $S$ and a second leaf $S$, fan on the second to make three copies. Keep one intact and trim two to $S$. This restores both leaves one level higher. Discard unused siblings and remove the final extra at the top. For a terminal unit under a principal, trim it to $1[S]$ and fan to supply the two leaves. On return at the first node of that principal, keep $x$ shortened copies and two leaves, realizing the repeat branch.

== One substitution at a positive terminal

For $D_(u+1)0$ put $l=u+1$, $p=l+1$. At the nearest enclosing $D_v$ with $v<=u$, start at the last node labelled $l$ in its staircase. Write the path to the terminal as
$ a_0=l, quad a_1,...,a_m>l, quad a_(m+1)=p. $
There are $m>=5$ intervening nodes. Let $W_j$ be the earlier children at position $j$. Descend one node into the terminal and trim its repeated children to $x+2$ copies of $S$. Delete temporary copies, preserving every $W_j$.

*Mark.* A round starts with $k+1$ tokens, $k>=2$. Define $K_(m+1)=p[S^k]$ with $k$ sibling leaves and set $K_j=a_j[W_j,K_(j+1),a_(j+1)]$ working back to zero. At each level fan four ways. Keep the marked path, a bare copy of its root and two leaves for the next fan. Remove spare extras from the retained copy. This leaves $K_0$ with two extra leaves.

*Carry.* For $j=0,...,m-1$, fan on the last leaf to make two siblings. Store $K_0$ plus a spare in the first on the initial pass. Later store the preceding payload under a new $l$ with a spare. Retain $a_j[W_j,K_(j+1)]$ in the second. Its active leaf is the mark $a_(j+2)$.

The mark's third ancestor contains the stored sibling. It has label at least $l$ even at the first pass, since the anchor ends a run of five or more $l$ nodes. Expand. Keep only the stored sibling in the copy and lower its parent and both links to $l$. Delete the original stored sibling. Pass the copied spare up the links, restoring two leaves at the next frame. Drop the old terminal on the last pass. The first pass produces four $l$ nodes including the copied anchor. Each later pass adds four more.

After $m$ passes remove the marks from the copy. Both contexts retain their waiting branches. The inserted run has length $4m$, and the terminal has $k$ tokens. Repeat inside the copy for $x$ rounds in all. The final two tokens give the unit and return leaves. This encodes $a[x]$. #q

#pagebreak()
= Checking the results

The #link(project+"tree/710c2792db3fd38f295f2fa2a365dfc5f877da0a")[proof revision] fixes the two Lean projects and all source links in this paper. From the project root run

```sh
python3 -B paper/61/check.py
bash paper/61/replay.sh
```

The first command requires only Python. It reconstructs the bit string from the term, checks the small normal forms and compares the first 24 tree transitions with β-reduction at inputs two through nine. At input two it also checks a prefix involving $C_16$. After three and eighteen uses of the fan identity the terms have 42,802 and 537,142 unshared bits, respectively. Neither is the output. See the #src("paper/61/check.py")[Python checker] for the open equation used to skip repeated reductions.

The second command includes the first, builds with Lean 4.37.1 and displays the #src("paper/61/Review.lean")[theorem statements and axioms]. The #src("paper/61/replay.txt")[saved replay] records `leanchecker` accepting all three new modules. Nanoda checked 11,007 declarations in the exported dependency closure. The allowed axioms are propositional extensionality, classical choice and quotient soundness. These are checks of the same proof objects. The reader still has to compare the formal definitions with the intended mathematics.

This AI-assisted working paper extends the project's #src("output/pdf/fourth-call.pdf")[earlier work on closed programs]. The strict valuation, finite hierarchy and successor bounds are the new results here. Section 15 uses an external theorem. The upper simulation in Section 16 remains handwritten. We make no claim of peer review or a world record.

== References
#set text(size:10.65pt)
#set par(leading:.51em,spacing:.82em,justify:false)

[1] Patcail. #link(pat)[#emph[Lambda Calculus Hydra Proof]]. Part 2, pp. 17–26. See the question about the two-copy operator on the last page.

[2] John Tromp. #link("https://doi.org/10.4230/DagSemProc.06051.4")[Binary Lambda Calculus and Combinatory Logic]. #emph[Dagstuhl Seminar Proceedings] 06051 (2006).

[3] Wilfried Buchholz. #link("https://epub.ub.uni-muenchen.de/3841/1/3841.pdf")[A new system of proof-theoretic ordinal functions]. #emph[Annals of Pure and Applied Logic] 32 (1986), 195–207. See Section 3, Theorem 3.7 and equation (4) on p. 206.

[4] Ulrik Buchholtz, Gerhard Jäger and Thomas Strahm. #link("https://home.inf.unibe.ch/gerhard.jaeger/16-Buchholtz-Jaeger-Strahm.pdf")[Theories of proof-theoretic strength $psi(Gamma_(Omega+1))$]. See the introduction on the ordinal of $"ID"_1$.

[5] Wilfried Buchholz and Stanley S. Wainer. #link("https://epub.ub.uni-muenchen.de/3843/1/3843.pdf")[Provably computable functions and the fast growing hierarchy]. #emph[Contemporary Mathematics] 65 (1987). See pp. 180–181, Definition 3 on pp. 183–184 and Theorem 5 on p. 193.
