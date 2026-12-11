# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    When zero transfer on an oriented circulant graph occurs exactly at the reduced residues

## Original statement

    Let $U(t)=\exp(-itH)$ and let $S_{n,C}$ be the set of vertices $v$ for which $U(t)_{v,0}=0$ for every real $t\ge 0$. Write $[a]_n$ for the representative of a residue in $\{0,\ldots,n-1\}$. Determine precise algebraic conditions on the connection set $C$ under which
    $$
    S_{n,C}=\{v\in\mathbb Z/n\mathbb Z : \gcd([v]_n,n)=1\}.
    $$
    
    The Lean target specifies a criterion in terms of cyclotomic divisibility. Write $\Phi_d$ for the cyclotomic polynomial of order $d$. For each $0\le j<n$, form the following polynomials in $\mathbb Q[X]$:
    $$
    F_j(X)=\sum_{c\in C}\bigl(X^{[jc]_n}-X^{[-jc]_n}\bigr),
    \qquad
    P_j(X)=\sum_{\substack{0\le k<n\\ \Phi_n\mid(F_k-F_j)}}X^k.
    $$
    The target asserts that the displayed equality for $S_{n,C}$ holds if and only if
    $$
    \{d\in\mathbb Z_{>0} : d\mid n\text{ and }\Phi_d\mid P_j\text{ for every }0\le j<n\}=\{n\}.
    $$
    In Lean, membership in $S_{n,C}$ is expressed by $(H^m)_{v,0}=0$ for every integer $m\ge 0$. This is the walk power criterion of Song and Lin for distinct vertices, with $m=0$ accounting for the origin.

## Source or original work

    Xingkun Song and Huiqiu Lin, Zero transfer on mixed graphs, arXiv preprint, version one, August 2026. Section Five, Future Work on zero transfer and number-theoretic structures, page eighteen, final paragraph before the references.

## Definitions and assumptions

    Let $n$ be a positive integer and let $C$ be a subset of $(\mathbb Z/n\mathbb Z)\setminus\{0\}$ with $C\cap(-C)=\varnothing$. Assume the underlying undirected graph of $G(\mathbb Z/n\mathbb Z,C)$ is connected. The graph has an arc from $a$ to $b$ exactly when $b-a\in C$. Its Hermitian adjacency matrix $H$ has entry $i$ at $(a,b)$ for an arc from $a$ to $b$, entry $-i$ for an arc from $b$ to $a$, and entry zero otherwise.
