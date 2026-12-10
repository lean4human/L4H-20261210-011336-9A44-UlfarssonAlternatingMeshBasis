# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ulfarsson’s Alternating Mesh-Pattern Basis Conjecture (2.4.2)

## Original statement

    Let $S_n$ be the symmetric group on $\{1,\ldots,n\}$, let $A_n$ be its alternating subgroup of even permutations, and set $A=\bigcup_{n\ge 0}A_n$. For every set $P$ of mesh patterns that is a basis for $A$, show that
    $$
    P=\bigl\{(p,\{0,\ldots,n\}\times\{0,\ldots,n\}): n\ge 0,\ p\in S_n\setminus A\bigr\}.
    $$
    Thus the basis consists of the fully shaded mesh pattern for each odd permutation.

## Source or original work

    Henning Ulfarsson. BiSC: An algorithm for discovering generalized permutation patterns. arXiv:2411.17778v1 (2024). DOI 10.48550/arXiv.2411.17778. §2.2, p. 8, Conjecture 2.4.2, under “The dihedral and alternating subgroups.” The paragraph introducing the alternating case starts on p. 7.

## Definitions and assumptions

    A mesh pattern of length $k$ is a permutation $p\in S_k$ with a set of shaded cells $R\subseteq\{0,\ldots,k\}\times\{0,\ldots,k\}$. An occurrence in a permutation $\pi$ selects positions in increasing order whose values have relative order $p$. Each unselected point lies in the cell indexed by the number of selected positions strictly to its left and the number of selected values strictly below its value. All these cells must lie outside $R$. The set $\operatorname{Av}(P)$ consists of the permutations that contain no member of $P$. A basis for $A$ satisfies $\operatorname{Av}(P)=A$ and no proper subset of $P$ has this avoidance set. Length zero is allowed.
