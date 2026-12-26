# Ruling out every numeral by erasure

The 41-bit rank **221851504**, `01000110100001100001110000001111100111010`, has **no Church output on any input**. This is a literal β-normal-form assertion, with no η. The proof leaves open whether the body that remains eventually normalizes.

## An invariant under every β step

Say an expression is safe if no abstraction has a bare variable as its entire immediate body. Thus $\lambda x.x$ and $\lambda x y.x$ both fail, but $\lambda x y.x\,y$ passes. The property is preserved by β-reduction. At a redex $(\lambda x.E)A$ the expression $E$ has an application or abstraction at its root. Substitution cannot change that root. For the same reason substitution cannot make an existing binder's body a bare variable, and copied binders from $A$ were already safe.

This yields a rejection method for a closed program $P$. Compute $P\,u\,v$ on distinct fresh variables $u,v$ and look for a safe residual containing neither variable. If there is such an $R$, every supposed Church output on any closed input $M$ would imply
$$R =_\beta P\,M\,v =_\beta C_k\,v.$$
For $k>0$, the normal form on the right mentions $v$, which cannot be introduced by reducing closed $R$. For $k=0$ it is $\lambda x.x$, forbidden by the invariant. Both statements use confluence and require no normalization assumption about $R$.

## How the variables disappear

Write $D a=a\,a$, $K a b=a$ and $B a b c=a(b c)$. The program is $P=D F$ with
$$F a=a\,(\lambda b.a\,(\lambda c d.a(c d)))=a\,(K(a(B a))).$$
For arbitrary $p$, put $J_p=B p (B(B p))$. Then
$$F(K z)=z,\qquad F(B p)=K(p J_p).$$
These are β identities. In the second one, applying $B p$ to a constant gives the constant with $p$ applied to its value. Thus
$$P=F F=F(K(F(B F)))=F(B F)=K(F J_F).$$

Now write $J=J_F$, $A=J(B J)$ and $G=B F J$. Since $J t=F(B(B F)t)$,
$$
F J=J(K A)=F(K(B F A))=B F A.
$$
Moreover $B(B F)(B J)$ reduces to $\lambda x y.F(J(x y))$, also the expansion of $B G$. Hence
$$
A=F(B G)=K(G J_G),\qquad
P\,u\,v=F J\,v=F(A v)=F(G J_G).
$$

The residual uses only application, $B$, and the original $F$ with its displayed inner lambdas. They are all safe. The auxiliary $K$ used in the calculation has disappeared.

## Replay

[erase41.py](../erase41.py) runs the syntactic search directly on the source by taking head steps on the two fresh variables, then simplifying inside the two sides of the resulting application. It needs no combinator names or assumed identities. A residual that still contains either variable fails the test. The step and size limits can prevent a proof and never establish the claim by themselves. Replay `python3 -m unittest -v test_erase41`.
