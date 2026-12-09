# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Clarke–Davis–Higashitani Remark 4.4 on a direct bijection for two-row preorder polytopes

## Original statement

    For every $n\ge 0$, put $\tau(n)=C_n\times C_2$, with the product order, where $C_j$ is the $j$-element chain. Define the preorder polytope by
    
    $$
    Q_{\tau(n)}=\left\{x\in\mathbb R^{C_n\times C_2}:
    x_a\ge 0\ \text{for all }a,\quad
    \sum_{a\in I}x_a\le |I|\ \text{for every order ideal }I\right\}.
    $$
    
    Let $V(Q_{\tau(n)})$ be its real extreme points and let $\Pi_n$ be the set of order-isomorphism classes of finite posets whose rank conditions are given below. Construct the maps and prove both inverse laws.
    
    $$
    F_n\colon V(Q_{\tau(n)})\longrightarrow\Pi_n,\qquad
    G_n\colon \Pi_n\longrightarrow V(Q_{\tau(n)}),\qquad
    G_n\circ F_n=\mathrm{id}_{V(Q_{\tau(n)})},\quad
    F_n\circ G_n=\mathrm{id}_{\Pi_n}.
    $$
    
    Use the canonical chain $\varnothing=I_0\subsetneq\cdots\subsetneq I_k$ of Proposition 4.2 on the vertex side. If $e_j$ is the maximum of $I_j\setminus I_{j-1}$, the coordinates are
    
    $$
    x_{e_j}=|I_j|-|I_{j-1}|,
    \qquad
    x_a=0\quad\text{if }a\notin\{e_1,\ldots,e_k\}.
    $$
    
    Read the endpoints by column as $B,U,L,X,D$ for no endpoint, an upper endpoint, a lower endpoint, both separate endpoints, and a single diagonal move, respectively. In each segment between diagonal moves, list the upper endpoints in order and then the lower endpoints in order. Recode the word to a path of consecutive-rank cover matrices, using the fixed decoding table in the Lean target. The inverse reads a representative's cover matrices up to relabeling, reverses the word recoding, and recovers the ideal-size increments. The frozen Lean target specifies the graph of this correspondence.

## Source or original work

    Oliver Clarke, Robert Davis, and Akihiro Higashitani, Vertices of Preorder Polytopes, arXiv:2612.13283v1 (2026). Section 1, pp. 1–2, and Section 4, pp. 10–13. The question is Remark 4.4 on p. 13.

## Definitions and assumptions

    The finite poset has a least element $\hat 0$ of rank $0$. Every saturated chain from $\hat 0$ to an element $p$ has length $\operatorname{rk}(p)$, counted in cover steps. Its maximum rank is $n+1$, with exactly two elements at each rank $1,\ldots,n+1$. Maximal elements may occur at different ranks. Isomorphisms preserve and reflect the underlying order. For $n=0$, $C_0$ is empty and the sole vertex is the empty vector. The only poset class has $\hat 0$ and its two covers.
