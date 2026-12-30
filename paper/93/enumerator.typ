// Compile in paper/93. See README.md for the source archive and replay.
#let ink = rgb("#142d3b")
#let accent = rgb("#006864")
#let rust = rgb("#9e3d22")
#let muted = rgb("#435967")
#let hair = rgb("#afc3c6")
#let wash = rgb("#edf5f3")
#let mono = "DejaVu Sans Mono"
#let project = "https://github.com/rain-1/church-growth/"
#let baseline = project+"blob/1854b18049bd6ff770b8594d426167be803ec4c1/"
#let edition = project+"tree/main/paper/93/"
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
#let br = $arrow.r^ast$
#let concat = $parallel$
#let appl = $upright("A")$
#let bits = $upright("bits")$
#let idty = $I$
#let yes = $checkmark$
#let addr = $ell$
#let ar = $arrow.r^ast$
#let fin = $upright("end")$
#let val = $upright("val")$
#let pre = $upright("pre")$
#let ct = $upright("count")$
#let nxt = $upright("step")$
#let dbl = $upright("dbl")$
#let pd = $upright("pred")$
#let stamp = [Church Growth project #h(5pt) · #h(5pt) Working paper 02 #h(5pt) · #h(5pt) December 2026]
#set document(title:"A 93-bit lambda enumerator", author:"Church Growth project",date:none,
  description:"An explicit compiler from SK expressions to Church numeral addresses, with applications to record growth.")
#set page(paper:"us-letter",margin:(x:80pt,top:64pt,bottom:60pt),
 header:context {if counter(page).get().first()>1 [
  #set text(size:9pt,fill:muted)
  #smallcaps[Church Growth]#h(1fr)#emph[A 93-bit lambda enumerator]
  #v(-5.4pt)
  #line(length:100%,stroke:.5pt+hair)
 ]},
 footer:context [
  #line(length:100%,stroke:.5pt+hair)
  #v(-5pt)
  #text(size:9pt,fill:muted)[Working paper 02 #h(6pt) · #h(6pt) December 2026]#h(1fr)#text(size:9.5pt,fill:accent,weight:"bold")[#counter(page).display("1")]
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
#let program = "000101010110000000010111100101111011001011000000001011110100111010000011000000110111000101010"

#tag[COMPUTABILITY   /   UNTYPED LAMBDA CALCULUS]
#v(13pt)
#text(size:34pt,weight:"bold")[A 93-bit lambda enumerator]
#v(0pt)
#text(size:18pt,fill:accent)[How a Church numeral can select any closed term]
#v(8pt)
#text(size:11pt,fill:muted)[#stamp]
#v(6pt)
#line(length:100%,stroke:.7pt+hair)

*Abstract.* We give a closed term $U$ of 93 bits in Tromp's binary lambda calculus and a compiler assigning each closed lambda term $P$ a natural number $n$ such that $U thin C_n$ reduces to $P$ by β-contractions alone. Here $C_n$ is the ordinary Church numeral. The decoder builds a binary tree of possible programs implicitly. At the selected leaf a program reconstructs the address that selected it, computes the number of arguments still waiting, and discards them. The binary length of $n$ is affine in the symbol counts of an SK expression for $P$. A second compiler controls the leading digits and exact length of an address. For every fixed target and all sufficiently large $N$, some address in $(N,N+12 N^(863/864)]$ yields that target. The same intervals contain numeral outputs exceeding any prescribed total computable bound, once $N$ is large enough for that bound.

== 1. One number, three jobs

A Church numeral offers a remarkably narrow interface. Hand it a function and a starting point, and it repeats the function. How can this one operation deliver an arbitrary program, including a program that never finishes?

Consider the following expression. Application associates to the left. The usual combinators $I$, $K$ and $S$ are expanded in the bit string below.
$ G thin g thin t thin x &= g thin (g thin t thin (x thin S thin K)) thin (lambda a b. b thin x), \
 U &= lambda n. n thin G thin I thin n thin n. $
#panel[#align(center)[#text(font:mono,size:7.55pt,program)]]
The first occurrence of $n$ sets the depth of a binary tree. The second skips a precise number of leaves. The third supplies their common starting term. The binary digits of $n+3$ determine which instructions the selected leaf will execute.

#thm[*Theorem 1.* For every closed $P$ there is an effectively computable $n$ with $U thin C_n ar P$ up to renaming bound variables. Given an SK tree of $m$ nodes whose literal expansion reduces to $P$, the compiler uses at most $26 thin 859 thin 266 + 906m$ binary digits for $n$. The same address witnesses the reduction and the length bound.]

The constant is large. Our explicit address for the identity occupies 26,863,706 binary digits. The small object in this theorem is the decoder.

#pagebreak()
= 2. What the 93 bits buy

We use pure untyped lambda calculus. A term is closed if every variable occurrence has a binder. A contraction replaces $(lambda x.M) N$ by the capture-avoiding substitution $M[x:=N]$. Write $ar$ for zero or more such contractions, allowing reduction anywhere and identifying terms up to α-renaming. Two terms are β-convertible if one can pass between them using contractions and their inverses. We never use η-contraction.

A closed term $E$ is a #emph[lambda enumerator] if every closed $P$ is β-convertible to $E thin C_n$ for some $n$. It is #emph[reducing] if one can ask for $E thin C_n ar P$ instead. Statman's theorem establishes that every enumerator is reducing [1]. We construct the forward path directly because we want a size bound on that particular witness.

Our conventions are
$ I &= lambda x.x, quad K = lambda x y.x, quad S = lambda x y z.x z (y z), \
 C_n &= lambda f x.f^([n])(x), quad Z = C_0. $
The brackets denote iteration, with $f^([0])(x)=x$. We treat the displayed combinators as literal lambda terms. In particular $C_1$ and $I$ have different normal forms. A successful reduction to a target never requires that target to have a normal form.

#thm[*Two separate questions.* To enumerate a term, it suffices to reach its syntax and stop. To measure a score, we continue by repeatedly contracting the leftmost outermost redex, even under a lambda. This is full normal order. A score exists only if this process ends at a literal Church numeral.]

== Counting the decoder

In binary lambda calculus [2], prefix an abstraction with `00` and an application with `01`, followed by its function and argument. A variable bound by the $i$th enclosing lambda, counting outwards from one, costs $i$ ones and a terminating zero. There is no sharing. The same term, with all names removed, is
#panel[#align(center)[#raw("λ. 1 (λ.λ.λ. 3 (3 2 (1 (λ.λ.λ. 3 1 (2 1)) (λ.λ. 2))) (λ.λ. 1 3)) (λ. 1) 1 1")]]
#align(center)[#set text(size:10.65pt)
#table(columns:(auto,auto,auto,auto,auto,auto),align:(left,right,right,right,right,right),
 bar,[*Part*],[*Binders*],[*Applications*],[*Variables*],[*Closed inserts*],[*Bits*],
 rule,[$G$],[10],[14],[19],[$23+7$ for $S,K$],[73],
 [Outer term],[2],[8],[6],[4 for $I$],[20],bar)]
The table counts bits contributed by each part. In $lambda a b.b x$ the index of $b$ is one. Replacing it by $a$ would cost one extra bit and change the instruction set.

== Three costs that must be kept separate

We charge 93 bits for $U$. The address compiler runs outside $U$ and is described in Sections 4 to 9. The address cost $ell(n)$ is the length of the ordinary binary representation of $n$. The actual operand $C_n$ costs $5n+6$ bits before reduction. In particular, Theorem 1 gives no useful upper bound on the time needed to execute the application in practice.

#pagebreak()
= 3. Selecting leaf #h(1pt)$n+3$

Put $L(x)=x S K$ and $H(x)=lambda a b.b x$, choosing fresh binders. A zero chooses $L$, a one chooses $H$. Write $V_w(x)$ for following the word $w$ from left to right, so $V_(u v)(x)=V_v(V_u(x))$. For $0<=i<2^n$, write $w$ for the binary expansion of $i$ in exactly $n$ digits, padded on the left with zeroes, and put $x_i=V_w(C_n)$.

*Lemma 2 (fold).* $U thin C_n ar C_n thin x_0 thin x_1 dots.h x_(2^n-1)$.

*Proof.* The term $(G^([j]) I) t x$ appends to $t$ all depth-$j$ descendants of $x$ in lexicographic order. At zero this is $I t x ar t x$. For the step, $G g t x ar g (g t (L(x))) (H(x))$. The inner call appends the left half, then the outer call appends the right half. Take $j=n$ and $t=x=C_n$. #q

#fig("fold","A depth-three binary tree with leaves 000 through 111 in lexicographic order.",1)[Every node has the same two successors. The full tree describes a reduction. The compiler never builds this tree.]

== How the first two leaves become instructions

Let $n>=9$ and $n equiv 4 mod 5$. Then $L^([2])(C_n) ar I$. To see this, reduce it to $(S^([n]) K) S K$. More generally $(S^([j]) K) u v$ reduces to the $j$th entry of the sequence starting at $a_0=u$, $a_1=v$ and continuing by $a_(i+2)=a_i a_(i+1)$. Indeed $S t u v ar t v (u v)$ shifts the pair forward. Starting at $S,K$, the entries reduce to
$ S, quad K, quad Z, quad K Z, quad I, quad Z, quad Z, quad I, quad I, quad I, quad dots.h $
For instance $a_4 ar Z (K Z) ar I$, and $a_5 ar (K Z) I ar Z$. Two successive identities force identity thereafter. Further zeroes follow a cycle, each arrow denoting one $L$ followed by reduction,
$ I arrow.r Z arrow.r K arrow.r S arrow.r (lambda a b.a b a) arrow.r I. $
Consequently $x_0 ar K$ and $x_1 ar H(Z)$, by counting the first $n$ and $n-1$ zeroes respectively.

#thm[*Lemma 3 (selection).* If $n>=9$ and $n equiv 4 mod 5$, then
$ U thin C_n ar x_(n+3) thin Z thin x_(n+4) dots.h x_(2^n-1). $
The selected leaf therefore receives exactly $2^n-n-3$ arguments.]

*Proof.* $C_n K (H(Z))$ produces $K^([n])(H(Z))$. Each $K$ removes one argument without inspecting it, so leaves 2 through $n+1$ disappear. Then $H(Z) a b ar b Z$ skips leaf $n+2$ and puts leaf $n+3$ in control. Count $Z$ as well as the $2^n-(n+4)$ later leaves. #q

#pagebreak()
= 4. Programming a leaf

At $n=9$ the selector puts leaf 12 in control. If that leaf were the identity, it would immediately pass control to $Z$. Merely placing a target at the right address would lose it.

#fig("selector","For n equal to nine, leaf 12 receives Z and leaves 13 to 511. The first 12 leaves served for selection.",2)[A selection trace. All leaves to the right of the selected one remain on the application spine. The first argument on the new spine is always $Z$.]

We solve two problems separately. First we make the selected leaf hold an arbitrary closed expression. Then we give that expression enough information to dispose of the remaining arguments. Throughout the first part, $x$ may be a free variable. This makes our instruction equations safe to use even when $x$ is later replaced by a divergent program.

== Instructions discovered by reduction

Put $k(x)=lambda z.x$, $D(x)=lambda a.a x$ and $B(x)=lambda a b.x(a b)$. Words concatenate in execution order. Each of the following reductions can be performed without contracting a redex in $x$.

#align(center)[#set text(size:10.7pt)
#table(columns:(auto,auto,1fr),align:left,
 bar,[*Word*],[*Result on x*],[*Reason*],rule,
 [`10`],[$k(x)$],[$H(x) S K ar K x ar k(x)$.],
 [`1100`],[$D(x)$],[$H(H(x)) S K S K ar H(x) K ar D(x)$.],
 [`10100`],[$x$],[Two copies of `10` give $k(k(x))$. Apply $S,K$.],
 [`111000`],[$I$],[Split as `1 1100 0`. Then $D(H(x)) S K ar S (H(x)) K ar lambda z.(K z) x ar I$.],
 bar)]

One more calculation is enough. Reading `1100` twice and then `00` gives
$ D(D(x)) S K S K &ar S (D(x)) K S K \
 &ar D(x) S (K S) K ar S x (K S) K ar x K S. $
Prepending `1` therefore gives a word sending $x$ to $H(x) K S ar S x$. Prepending `10` to that gives $S (k(x)) ar B(x)$. This is precisely the application instruction in Barker's Jot [3]. Its word here is `1011100110000`. The next section inserts five extra digits to control the address modulo five.

#secondary[*Discovery versus proof.* We found short instruction sequences by normalizing words on a fresh variable. A finite search can find identities. Each displayed derivation establishes one independently of the search strategy or the treatment of unsuccessful attempts.]

#pagebreak()
= 5. Three letters and a reset

Use an alphabet of three letters $A,K,S$. In a prefix SK tree, $A$ denotes a binary application node and $K,S$ denote leaves. Write $q(P)$ for this string when $P$ is an SK tree. The following code $e$ replaces each letter by a binary word. Extend $e$ to strings by concatenation and let $[v]$ be the base-two value of a binary string $v$.

#align(center)[#set text(size:10.7pt)
#table(columns:(auto,auto,auto,auto,auto),align:(center,left,right,right,left),
 bar,[*Letter*],[*Binary word*],[*Length*],[*Value*],[*Action on x*],rule,
 [$K$],[`11001000`],[8],[200],[$x K$],
 [$S$],[`10110011000010100`],[17],[91,668],[$x S$],
 [$A$],[`101110010100110000`],[18],[189,744],[$lambda a b.x(a b)$],bar)]

For $K$, the split `1100 10 0 0` yields $D(x)$, then $k(D(x))$, then $K x$, then $x K$. For $S$, first read `10`, then use the calculation ending in $x K S$ in Section 4 with $k(x)$ in place of $x$. Finally read the identity `10100`. For $A$, remove the same identity from `1011100 10100 110000` to recover the thirteen-step word.

*Lemma 4 (push).* $V_(e(q(P)))(x) ar x P$ for every SK tree $P$, with the atoms of $P$ expanded as literal lambdas.

*Proof.* The table proves the two base cases. For an application $P=M N$, the code is $A q(M) q(N)$. The first instruction gives $B(x)$. By induction the others give $B(x) M N ar x (M N)$. We can leave both subtrees untouched. #q

For example, the code of $(S K) K$ is `AASKK`. Group it as $A thin (A S K) thin K$. Starting at $x$, the outer application instruction builds $B(x)$. The inner tree and last leaf then produce
$ B(x) thin (S K) thin K ar x ((S K) K). $
The two application nodes have preserved the parentheses. Reading just the three leaves would have given $x S K K$ instead.

== Fixing the residue without a padding search

Take the header $h=$ `100111000`. Its last six digits reset #emph[any] input to $I$, and $[h]=312 equiv 2 mod 5$. Every row in the table satisfies
$ 2 dot 2^(|e(d)|)+[e(d)] equiv 2 mod 5. $
Thus for any letter string $w$, set $m=[h thin e(w)]$ and $n=m-3$. Then $n equiv 4 mod 5$. If the binary string has length $l$, then $n >= 2^(l-1)-3>=l$ since $l>=9$. Leading zeroes in the $n$-digit path to leaf $n+3$ do no harm. The header erases their effect. If $w=q(P)$, that leaf reduces to $I P ar P$.

#thm[*Example.* For $w=K$ the index is $312 dot 256+200-3=80 thin 069$. This places $K$ at leaf 80,072. It still leaves $2^(80 thin 069)-80 thin 072$ arguments waiting. They would immediately consume the two binders of $K$. We have placed a program at the desired leaf and still need to protect it.]

#pagebreak()
= 6. The program that counts its own arguments

If $r$ arguments remain on a spine, $K^([r]) P$ will absorb exactly those arguments and expose $P$. The difficulty is that $r$ depends on the address, which depends in turn on the entire code of the program that is supposed to calculate $r$.

For a string $a$ of letters let $W(a)$ be a data representation of it as a lambda term. We will give an explicit quotation algorithm $Q$ such that $Q(a)$ is prefix SK syntax for a term reducing to $W(a)$. For strings $a,b$ form the word
$ w(a,b) = upright("AAA") thin a thin Q(a) thin Q(b) thin b, quad m(a,b)=[h thin e(w(a,b))]. $
For $m>=312$ put $r(m)=2^(m-3)-m$. This is the required number of erasures for $n=m-3$.

#fig("packet","Three application markers combine T, its code as data, the target code as data and the target. T reconstructs the address and discards the suffix.",3)[The two middle arguments are strings as data. They let the first field compute the length of the unwanted suffix without evaluating the last field.]

*Lemma 5 (self-description).* Suppose a fixed closed term $T$ satisfies, for all strings $a,b$ and every closed $P$,
$ T thin W(a) thin W(b) thin P ar K^([r(m(a,b))]) P. $
Then $U$ is a reducing enumerator.

*Proof.* First choose $T$. Only now translate $T$ and the desired target $P$ into SK, with respective codes $a$ and $b$. We give the translation in Section 8. The three leading application nodes make $w(a,b)$ code a tree reducing to $T thin W(a) thin W(b) thin P$. At $n=m(a,b)-3$ Lemmas 3 and 4 put exactly that expression before $r(m(a,b))$ arguments. Apply the hypothesis. Each $K$ then consumes one argument and the result is the original $P$. No reduction inside $P$ or inside a discarded argument is necessary. #q

The order of definition matters. $T$ knows the alphabet, the quotation rule and the packet format. It receives its own description as ordinary data. It never needs a literal copy of its own description in its source.

To see why $Q(b)$ matters, imagine replacing the target by a divergent term of a different length. The number of arguments to erase changes. Asking the new target for that information could run forever. The quotation lets the program read the length safely, even in this case.

#pagebreak()
= 7. A concrete arithmetic payload

We now build the term assumed in Lemma 5. It is convenient to read a word as an instruction for folding over its letters. Let $pi_A,pi_K,pi_S$ be the three projections on arguments in that order. Define
$ W(epsilon) &= lambda f x.x, quad J_d = lambda t f.f thin pi_d (t f), \
 W(d v) &= J_d W(v). $
Here $epsilon$ is the empty string. In this section $q$ of a lambda term means its SK code by Section 8. Put $p_d=A q(J_d)$, $z=q(W(epsilon))$. Quoting a string now requires only a substitution of fixed blocks,
$ Q(d_1 dots.h d_j)=p_(d_1) dots.h p_(d_j) z. $
Indeed each $p_d$ opens one application whose final operand is supplied by the rest of the string. This proves the quotation property by induction.

== Reading the same data twice

For three actions $F=(F_A,F_K,F_S)$ on an accumulator, set
$ nxt(F) = lambda d l x.l (d F_A F_K F_S x). $
Then $W(v) thin nxt(F) thin x$ performs the actions of $v$ in left-to-right order. For the empty string it returns $x$. For $d v$ it reduces to $W(v) thin nxt(F) (F_d x)$. For instance the word $K S$ reduces with this step and seed $x$ to $F_S(F_K x)$. The projection chooses the operation, and the remaining word receives the updated seed.

Let $D_i$ append binary digit $i$ to a Church integer. The two closed terms are
$ D_0 &= lambda m f x.m f (m f x), quad D_1 = lambda m f x.f(m f (m f x)). $
Let $F_d$ perform the digits of $e(d)$ by these operations. For a letter string $v$, write $F[v]$ for $lambda x$ followed by its successive actions on $x$. Set $J=nxt(F)$, $J'=nxt((F[p_A],F[p_K],F[p_S]))$ and $E=F[z]$.

With $u=W(a)$ and $v=W(b)$, the following accumulator is a Church numeral. Build $y_0$ by appending the digits of $h thin e(upright("AAA"))$ to $C_0$.
$ y_0 &ar C_([h thin e(upright("AAA"))]), quad y_1=u J y_0, \
 y_2 &= E (u J' y_1), quad y_3=E (v J' y_2), quad y_4=v J y_3. $
In order, the four updates append the encodings of $a,Q(a),Q(b),b$. Thus $y_4 ar C_(m(a,b))$ by the fold identity. All $F[p_d]$ and $E$ are fixed before the source of $T$ is known.

#thm[Set $T=lambda u v r. ct(y_4) K r$ with $y_4$ expanded as above. It remains to produce the Church numeral $C_(2^(m-3)-m)$ from $C_m$.]

#pagebreak()
= 8. From arithmetic to literal syntax

Define the predecessor and the erasure count by
$ pd &= lambda m f x.m thin (lambda g h.h (g f)) thin (lambda u.x) thin I, \
 ct &= lambda m.m thin pd thin ((pd (pd (pd thin m))) thin D_0 thin C_1). $

After $j>=1$ iterations of the first step function on $lambda u.x$, the accumulator reduces to $lambda h.h(f^([j-1])(x))$. Indeed the first step gives $lambda h.h x$, and applying the previous accumulator to $f$ adds one more $f$. Supplying $I$ at the end yields the desired predecessor. At zero, $(lambda u.x) I ar x$ gives zero again under the two binders.

On $C_m$ with $m>=312$, the inner expression in $ct$ doubles one exactly $m-3$ times. The outer $m$ then takes $m$ predecessors. Since $2^(m-3)>=m$,
$ ct thin C_m ar C_(2^(m-3)-m). $
Applying this numeral to $K$ and $r$ proves the hypothesis of Lemma 5.

== Why the direction of reduction matters

Suppose the requested program contains a redex that discards an enormous subterm. Reducing the redex too soon would lose that part of the requested syntax. We need an SK translation whose expansion can deliver the whole redex intact.

Eliminate binders from the inside out. On expressions over variables, applications and atoms $S,K$, use bracket abstraction in the following order.
$ [x] x &= S K K, \
 [x] M &= K M quad "if " x " is absent from " M, \
 [x] (M N) &= S ([x] M) ([x] N) quad "otherwise". $

*Lemma 6.* After expanding $S,K$, the expression $[x] M$ reduces to $lambda x.M$, with the same expansions on the right.

*Proof.* $S K K ar lambda x.x$, and $K M ar lambda x.M$ when $x$ is fresh. In the application case a contraction sequence gives $lambda x.([x] M) x (([x] N) x)$. By induction, each abstraction applied to $x$ returns its body. Stop before contracting any newly exposed application of $M$ to $N$. Choose fresh names throughout. #q

Consider $Delta=lambda x.x x$. Its translation is $S (S K K) (S K K)$. It reduces to $Delta$ by the lemma. For the target $Delta thin Delta$ we reduce each copy and stop. The compiler assigns this divergent term a 26,883,367-digit address. Trying to validate the compiler by comparing normal forms would fail on this example.

By structural induction the expansion of the translation of any closed $P$ reduces to $P$. The binder case uses Lemma 6, then the induction hypothesis under that binder. This justifies both translations in Lemma 5. We have proved the reduction assertion of Theorem 1 for the very address that we can now count.

#pagebreak()
= 9. What does an address cost?

We specify the syntax choices that affect the count. In the program $T$ of Section 7, bind the three actions once by writing
$ (lambda a k s u v r. ct(y_4) K r) thin F_A thin F_K thin F_S. $
Within $y_4$, use $a,k,s$ as the three actions in $J,J'$ and $E$. Each word action is a lambda over one seed followed by nested applications, with the last letter outermost. Build the three closed actions and $y_0$ directly from the digit operations. Expand all remaining definitions inline, keeping the final $K$ as an SK atom. Use Section 8 without any simplifications. This term reduces to the $T$ used in Lemma 5.

Write $w_d$ for the number of occurrences of letter $d$ in string $w$. The fixed program has code $a$ of length 30,083. Its counts and the costs of a letter in the two places where it occurs are as follows.

#align(center)[#set text(size:10.8pt)
#table(columns:(auto,auto,auto,auto,auto,auto),align:(center,right,right,right,right,right),
 bar,[$d$],[$a_d$],[$|p_d|$],[$|e(d)|$],[$|e(p_d)|$],[*Combined cost*],
 rule,[$A$],[15,041],[62],[18],[923],[941],
 [$K$],[7,713],[58],[8],[862],[870],
 [$S$],[7,329],[54],[17],[801],[818],bar)]

Here $z=$ `AKAASKK` costs 95 digits after encoding. Subtracting three preserves the bit length because the header starts at 312, well above the power of two 256. The header, the initial three applications and the two copies of $z$ cost $9+54+190$ digits. Adding both occurrences of the fixed program yields the formula
#thm[$ ell(n)=26 thin 859 thin 266 + 941 b_A + 870 b_K + 818 b_S. $]
A tree with $m$ nodes has $(m-1)/2$ applications and $(m+1)/2$ leaves. Its variable cost is at most $(1811m-71)/2$, hence less than $906m$. This completes Theorem 1. #q

== A complete example

Take the identity $lambda x.x$, with BLC `0010`. Its SK code `AASKK` contributes $2 dot 941 + 2 dot 870 + 818=4440$ digits. The packet has 1,806,061 letters. The binary index has 26,863,706 digits. These are counts for this compiler. The least index producing the identity could be far smaller.

#panel[*How to check it.* The #link(edition)[companion files] generate the exact digits of $n$. An independent SK evaluator reads the emitted program and its two quotations, leaving the arithmetic symbolic. It reconstructs the digits of $n+3$ and checks every one against the compiled address. See Section 13 for the boundary of this test.]

#pagebreak()
= 10. Choosing where a program appears

Theorem 1 gives one address. We now ask how large a gap can separate two appearances of a given program. Two extra data arguments let the compiler prescribe both the leading digits and the #emph[exact length] of an address.

#thm[*Theorem 7 (prefix blocks).* Fix an integer $q>=1$ coprime to 10 and a residue $t$ modulo $q$. There is a constant $C$ such that the following holds for every $s>=1$. Choose any binary prefix of length $s$ beginning with one and any $m$-node SK target. For every integer
$ k >= C + 906 m + 863 s + 688 thin 800 $
there is a $k$-digit index $n$ with that prefix, $n equiv t mod q$, and $U thin C_n$ reducing to the expanded target.]

*Proof.* Write $p$ for the value of the prefix and $c$ for its transcription with $K$ for zero and $S$ for one. Let $d$ be a word of padding letters. Use the packet
$ w = upright("AAAAA") thin a thin Q(a) thin Q(b) thin Q(c) thin Q(d) thin b. $
The new fixed program, with code $a$, receives the four words as data and then the target. For $L=|e(w)|$ and $v=[e(w)]$, a header of value $H$ will put the selected leaf at $m'=H dot 2^L + v$. Thus the index is $n=m'-3$.

== A header the program can recover

Fix $D$ with $2^D>=320q+1$. Choose the least integer $H$ strictly between $p dot 2^D$ and $(p+1) dot 2^D$ satisfying
$ H equiv 312 mod 320, quad H dot 2^L + v - 3 equiv t mod q. $
The first condition fixes six final bits to `111000` and the residue modulo five to two. The second specifies one class modulo $q$ because two is invertible there. The Chinese remainder theorem gives one class modulo $320q$ and the open interval contains at least that many integers. The reset and selection now work as before. Since $L>=2$, subtracting three cannot borrow past the chosen prefix. The length is exactly $s+D+L$.

The program can do this calculation before discarding the suffix. Read $c$ by a digit fold. Read $e(w)$ twice as in Section 7, starting the #emph[digit] folds at zero and one without a header. The two results are $v$ and $2^L+v$. Subtraction gives $2^L$. The bounded choice of $H$ and the remaining arithmetic are total computable operations on these numerals, hence lambda representable [4]. The final step uses $ct$ on $C_(m')$. All rules are fixed before taking the code $a$.

#panel[*Example.* For $q=1$ the compiler can take $D=9$. A prefix of `101` gives $p=5$. The least header value above $5 dot 512$ congruent to 312 modulo 320 is 2872, with binary expansion `101100111000`. The first three bits are prescribed and the last six perform the reset.]

#pagebreak()
= 11. Filling the gaps

With $d$ empty, the fixed overhead $C$ includes the program, header suffix, application nodes and four end markers. Add $906m$ as a bound for the target, $s$ for the prefix and at most $862s$ for its quotation. This gives at most $C+906m+863s$ digits.

A $K$ in $d$ adds exactly 862 digits, and an $S$ adds 801. There is no raw copy of $d$ to count. These numbers are coprime. For any required increase $r>=688 thin 800$, choose $0<=x<801$ with $862 x equiv r mod 801$. Then
$ y=(r-862x)/801 $
is an integer greater than $-1$, since $862 dot 800=689 thin 600$. So $x$ copies of $K$ and $y$ copies of $S$ suffice. Recomputing the header may change its digits but preserves its length. This proves Theorem 7. #q

== A window around every large number

#thm[*Corollary 8.* For every fixed closed $P$, every sufficiently large integer $N$ admits an index
$ N < n <= N+12 N^(863/864) quad "with" quad U thin C_n ar P. $
One may also fix $n equiv t mod q$ as in Theorem 7. The ratio of the guaranteed distance to $N$ tends to zero.]

*Proof.* Partition the $k$-digit integers into consecutive blocks by their first $s_k=floor(k/864)$ digits. Each block contains $2^(k-s_k)$ integers. For all sufficiently large $k$, Theorem 7 supplies the target in every block, because $k-863s_k >= k/864$ eventually covers every fixed cost. In fact the argument works uniformly for targets with at most $A log_2 k+B$ nodes for any fixed $A,B$.

Use the whole block after the one containing the $k$-digit number $N$. It has $k$ or $k+1$ digits. Since $s_(k+1)>=s_k$, its last index is at distance at most
$ 3 dot 2^(k-s_k) <= 6 dot 2^(863 k/864) < 12 N^(863/864). $
Translate $P$ once by Lemma 6 and follow the resulting reduction. #q

#fig("interval","The next complete prefix block after N can have twice the width of the current block when crossing a power of two.",4)[Crossing a power of two costs at most three old block widths in total.]

#secondary[*Weak-head divergence.* Take $P=Delta thin Delta$ from Section 8. Its only reduct is itself. By confluence the compiled application cannot reach a lambda, since that outer binder would persist in every common reduct. Such failures occur in every sufficiently large window.]

#pagebreak()
= 12. Large values in short intervals

A #emph[hit] at $i$ means full normal order, including under lambdas, reaches a literal Church numeral $C_j$ from $U thin C_i$. Its score is $j$. Put $R(N)$ equal to the largest such score for $0<=i<=N$, or $-1$ if there is none. Other normal forms and divergent computations contribute no score. Confluence and the normalization theorem make the forward reductions of this paper sufficient to certify hits.

#thm[*Theorem 9.* Fix any total computable $g: NN arrow.r NN$. For every sufficiently large $N$ there is a hit at some $n$ in $(N,N+12 N^(863/864)]$ whose score exceeds both $g(N)$ and $g(n)$. This remains true in any one of the progressions allowed by Theorem 7.]

*Proof.* For the next complete block in Corollary 8 let $j$ be the digit length of its indices. Use the SK program for the total computable function
$ h(j)=1+max_(0<=i<2^j) g(i). $
It has a fixed implementation on Church integers [4]. Supply $j$ by appending its binary digits using the two fixed SK implementations of $D_0,D_1$. This costs $O(log j)$ nodes, small enough for the uniform version of Corollary 8. Both $N$ and the address of the hit are below $2^j$. #q

Consequently $R(N)>g(N)$ eventually. Apply the result from $floor(N/2)$ with the computable benchmark $i mapsto max_(l<=2i+1) g(l)$. The entire window then lies below $N$ for large $N$. Theorem 9 concerns large #emph[values]. An earlier record may still be larger.

== What would it take to compute the record?

The function $R$ has Turing degree $0'$. Interleaving all computations up to $N$ gives increasing lower estimates. A halting oracle can decide which of the finitely many searches for a hit succeed. Run those searches to completion and take the maximum.

Conversely, from a machine and its input, compile a program returning its running time as a numeral if it stops, with no normal form otherwise [4]. Query $R$ once at the compiled address. If the machine ever halts, its time is bounded by the answer. Simulating for that long decides the question, with a negative answer to the query already ruling out halting.

#thm[*A limitation on prediction.* Imagine an algorithm that, given $N$, returns an upper bound on the scores in just this one short interval after $N$. Even if the algorithm were allowed finitely many mistakes, Theorem 9 applied to its output function would refute it on #emph[every] sufficiently large input.]

Each application $U thin C_n$ is an ordinary partial computation. The extra power enters when an outside observer demands a #emph[finished] maximum while some of the competitors may run forever.

#pagebreak()
= 13. Closed programs and reproducibility

Let $B(b)$ be the largest unshared BLC size of the full normal form of any closed source of at most $b$ bits, with zero for the empty set. Put $D_U(k)=R(2^k-1)$. Charging for the binary length of the address gives a precise comparison with the closed Busy Beaver problem.

#thm[*Proposition 10.* For some positive integers $a,c$ and all $b,k>=0$,
$ B(b)<=D_U(a b+c), quad 5D_U(k)+6<=B(5k+174). $]

*Proof.* For the first inequality, fix a simulator taking a numeral whose binary expansion is one followed by BLC source. It parses and normalizes on syntax and counts the bits of the full result, even if the result itself is nonnumerical. Return the count as a Church numeral. This partial computable operation has a fixed SK implementation [4]. Append each source bit with one fixed digit action. Theorem 1 gives an address with at most $a b+c$ digits. Choose $c$ large enough to include a zero hit. This route avoids assuming a linear bound for bracket abstraction.

Conversely, construct an input below $2^k$ by starting at $C_0$ and wrapping the seed in its successive digit operations. Bind $D_0,D_1$ once via $(lambda d_0 d_1.M) D_0 D_1$. They cost 30 and 35 bits, the two binders and two applications cost eight, and the seed costs six. Using a bound variable for each digit costs at most five bits including the application. Apply $U$ for another $93+2$ bits. The largest hit gives exactly $5D_U(k)+6$ bits. With no hit the left side is one and the budget already admits $I$. #q

== What the computer checked

The #link(edition)[source package] includes the manuscript, vector figures and four Python files. Run the following in its `paper/93` directory with Python 3.10 or later.

#panel[`python3 -B check.py` #h(14pt) `python3 -B -m unittest -v test_address` \
`python3 -B address.py --blc 0010` #h(9pt) `python3 -B window.py --prefix 101`]

The first check reduces open instructions and tests small folds and selectors. The second reads compiled SK with checked quotation steps, treating the digit operations and final count symbolically. It checks small examples of arithmetic separately. For Theorem 7 the implementation takes $q=1$, $D=9$ and chooses one of five header suffixes using the prefix modulo five. The fixed code has 56,339 nodes, giving $C=50 thin 300 thin 096$ in Theorem 7. The identity example begins `101` and has 50,995,803 digits.

Neither replay unfolds the astronomical operand $C_n$. The inductions and asymptotic results are mathematical proofs. They have not been formalized in a proof assistant.

#pagebreak()
= 14. Which problem has been made small?

Church numeral enumeration goes back to Kleene [5]. Statman's theorem [1] settles the qualitative question of reduction. What these results leave open is the joint cost of a concrete decoder and the addresses at which its forward reductions work.

The closest programming analogy is Borner's Jottary [6], based on Barker's Jot [3]. Jottary numbers a word $w$ by prepending a one and subtracting one from its binary value. Our #link(baseline+"reports/530-enumerators.md")[161-bit evaluator] respects that numbering. The 93-bit construction chooses its own numbering. The decoder leaves the task of counting discarded arguments to the program it finds.

Mogensen's evaluator [7] receives structured syntax. The 162-bit self-interpreter documented by Tromp and a9lim [8] has a prescribed stream interface. Here the compiler can choose among many numerals, and unused input need never be returned. These source lengths answer different questions.

== Two open problems

*How short can the decoder be?* The figure 93 is an upper bound. An improvement might come from replacing the two initial leaves by a different selector, provided the remaining instructions can still erase the root and construct applications.

*How evenly can one program recur?* Our bound spends up to 862 digits describing each prescribed digit inside the program. Can one avoid repeating the prefix as quoted data? A sharper gap theorem would improve our knowledge of this very same 93-bit term without changing a single source bit.

== References and provenance

#block[
#set text(size:10.65pt)
#set par(justify:false,leading:.52em,spacing:.57em)
#let doi(id,body) = link("https://doi.org/"+id,body)
#enum(numbering:"[1]",indent:0pt,body-indent:5pt,spacing:7pt,
 [H. Barendregt. #doi("10.1017/S0956796800000356")[Enumerators of lambda terms are reducing]. #emph[J. Functional Programming] 2 (1992), 233–236. See also the #doi("10.1016/0168-0072(94)00022-U")[constructive proof] (1995).],
 [J. Tromp. #doi("10.4230/DagSemProc.06051.4")[Binary Lambda Calculus and Combinatory Logic]. Dagstuhl Seminar Proceedings 06051 (2006), 1–20.],
 [J. Hemann and E. Holk. #doi("10.1145/2505341.2505348")[Visualizing the Turing Tarpit]. FARM (2013), 71–76. See #link("https://theincredibleholk.org/papers/farm2013.pdf#page=3")[Tables 2–3] for Barker's Jot.],
 [J. R. Hindley and J. P. Seldin. #emph[Lambda-Calculus and Combinators, an Introduction]. Cambridge (2008), #doi("10.1017/CBO9780511809835.005")[Chapter 4], especially Theorem 4.23.],
 [S. C. Kleene. #doi("10.1215/S0012-7094-36-00227-2")[λ-definability and recursiveness]. Duke Math. J. 2 (1936), 340–353. For the attribution see A. Polonsky, #doi("10.4230/LIPIcs.CSL.2011.458")[Axiomatizing the Quote], CSL (2011), 459.],
 [M. Borner. #link("https://text.marvinborner.de/2023-10-05-15.html")[Unary Combinatory Logic]. October 2023.],
 [T. Æ. Mogensen. #doi("10.1017/S0956796800000423")[Efficient self-interpretation in lambda calculus]. JFP 2 (1992), 345–364.],
 [J. Tromp, #link("https://tromp.github.io/cl/cl.html")[Binary Lambda Calculus]. a9lim, #link("https://github.com/a9lim/blam")[blam], self-interpreter and Lean proofs.])
]
#secondary[The #link(baseline+"reports/499-shorter.md")[original 93-bit note] records the discovery. This working paper adds the explicit compiler and local bounds. The project used AI assistance for exploration, implementation and writing. The paper has not undergone independent peer review.]
