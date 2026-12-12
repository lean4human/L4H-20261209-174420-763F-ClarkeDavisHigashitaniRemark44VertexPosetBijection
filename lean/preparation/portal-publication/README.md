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

## Source attribution

Authors: Oliver Clarke, Robert Davis, Akihiro Higashitani

Location: arXiv:2612.13283v1, Section 4, Remark 4.4, printed and PDF p. 13. The introduction restates the same open question on p. 2.

Clarke, Davis and Higashitani characterize the vertices using canonical chains in Proposition 4.2 and prove the enumeration in Theorem 4.3. Their Remark 4.4 cites OEIS A086405 for the poset enumeration and asks for the direct bijection. TrureTuring records a word and cover-diagram construction at commit 7d0e50a2d797b4dcaffdfbccd9e070a7b7c50718.

Previous manuscript commit: `ad1109b0bfb563493490e6d1aea4b6e682febcec`

## 中文题面

对每个 $n\ge 0$，设 $\tau(n)=C_n\times C_2$，取乘积序，其中 $C_j$ 是含 $j$ 个元素的链。设 $\mathcal J(\tau(n))$ 为全部序理想，预序多面体定义为

$$
Q_{\tau(n)}=\left\{x\in\mathbb R^{C_n\times C_2}:
(\forall a)\ x_a\ge 0,\quad
(\forall I\in\mathcal J(\tau(n)))\ \sum_{a\in I}x_a\le |I|\right\}.
$$

记 $V(Q_{\tau(n)})$ 为该多面体的实极点集，$\Pi_n$ 为满足下述秩条件的有限偏序集按序同构所得的类。构造以下映射并证明两条逆律。

$$
F_n\colon V(Q_{\tau(n)})\longrightarrow\Pi_n,\qquad
G_n\colon \Pi_n\longrightarrow V(Q_{\tau(n)}),\qquad
G_n\circ F_n=\mathrm{id}_{V(Q_{\tau(n)})},\quad
F_n\circ G_n=\mathrm{id}_{\Pi_n}.
$$

在极点一端取命题 4.2 的典范链 $\varnothing=I_0\subsetneq\cdots\subsetneq I_k$。若 $e_j$ 为 $I_j\setminus I_{j-1}$ 的最大元，则坐标为

$$
x_{e_j}=|I_j|-|I_{j-1}|,
\qquad
x_a=0\quad\text{if }a\notin\{e_1,\ldots,e_k\}.
$$

按列把无端点、仅上行端点、仅下行端点、两个分属不同行的端点及单个对角步分别记为 $B,U,L,X,D$。每个由对角步分隔的片段先按列排列上行端点，再按列排列下行端点。按冻结 Lean 目标中的固定译码表，将标记字词转换为相邻秩间的覆盖矩阵路径。逆向从代表元读取覆盖矩阵并消除秩内标号的影响，反解字词后由序理想大小的增量恢复坐标。冻结的 Lean 目标规定该对应的图。

## Mathematical value

Theorem 4.3 counts the vertices by a generating function whose numerator is one minus twice the variable and whose denominator is one minus six times the variable plus six times its square. Remark 4.4 records the same counts for order-isomorphism classes. A direct bijection recovers the class from a real extreme point and the coordinate vector from the class.

## 中文价值说明

定理 4.3 给出极点计数的生成函数。分子为一减去变量的两倍，分母为一减去变量的六倍再加上变量平方的六倍。注 4.4 指出序同构类有相同的计数。直接双射从实极点恢复序同构类，并从该类恢复坐标向量。
