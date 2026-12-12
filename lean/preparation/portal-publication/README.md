# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Caro–Zarb Problem 35 on the common limit of normalized minimum degree spreads

## Original statement

    For every pair of integers $d\ge 1$ and $k\ge 0$, is there a real number $c$ such that both real-valued sequences
    $$
    \frac{\operatorname{MT}(n,d,k)}{n}
    \qquad\text{and}\qquad
    \frac{\operatorname{MD}(n,d,k)}{n}
    $$
    converge to $c$ as the integer $n\ge d+1$ tends to infinity?

## Source or original work

    Yair Caro and Christina Zarb, Spreads of degrees in maximal degenerate graphs, 2026, Section Six, Problem Thirty-Five.

## Definitions and assumptions

    All graphs are finite, simple, and undirected. The $k$-spread of a graph $G$ is the maximum, over integers $a\ge 0$, of the number of vertices whose degrees lie in the closed interval $[a,a+k]$.
    
    A graph is $d$-degenerate if every nonempty subgraph has a vertex whose degree in that subgraph is at most $d$. A $d$-degenerate graph is edge-maximal if adding any missing edge on the same vertex set destroys $d$-degeneracy. A $d$-tree starts at the complete graph $K_d$. Each new vertex is joined to exactly the vertices of an existing $d$-clique.
    
    For $n\ge d+1$, let $\operatorname{MT}(n,d,k)$ be the minimum $k$-spread over $n$-vertex $d$-trees and let $\operatorname{MD}(n,d,k)$ be the minimum over $n$-vertex edge-maximal $d$-degenerate graphs.
