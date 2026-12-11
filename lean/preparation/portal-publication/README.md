# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Arbitrarily large antichains of equal-order trees in the independence polynomial order

## Original statement

    For every positive integer $k$, is there a positive integer $n$ and a family of trees $T_1,\ldots,T_k$, each with exactly $n$ vertices, such that for all distinct indices $i$ and $j$, neither $T_i\preceq T_j$ nor $T_j\preceq T_i$ holds?

## Source or original work

    Iain Beaton and Ben Cameron, On the largest real root of the independence polynomial of a unicyclic graph, second arXiv version, June 2022. Question Five point Three in the conclusion, on printed page twenty-three.

## Definitions and assumptions

    All graphs are finite, simple and undirected. A tree is a nonempty connected acyclic graph. For a tree $G$, let $\mathcal{I}(G)$ be the family of its independent vertex sets, including the empty set, and define its independence polynomial by $I(G,x)=\sum_{S\in\mathcal{I}(G)}x^{|S|}$. Write $\xi(G)$ for its largest real zero. For trees $H$ and $G$, define $H\preceq G$ to mean that $I(H,x)\ge I(G,x)$ for every real $x\in[\xi(G),0]$. Trees with the same independence polynomial represent the same element of the partial order on independence equivalence classes.
