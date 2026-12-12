# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Odd spanning trees in complements of graphs of diameter at least three

## Original statement

    Characterize when the complement $\overline{G}$ of a finite simple graph $G$ with $\operatorname{diam}(G)\ge 3$ has an odd spanning tree. Here the complement has vertex set $V(G)$ and joins exactly the pairs of distinct vertices that are nonadjacent in $G$. An odd spanning tree has odd degree at every vertex.
    
    Give a necessary and sufficient criterion in terms of the input graph. The Lean target asks for both directions of the following adjacency-based criterion. Choose one vertex $r$ and, for each sign assignment $\sigma\colon V(G)\to\{-1,1\}$, give an edge $uv$ of $\overline{G}$ weight $\sigma(u)\sigma(v)$. Form the weighted Laplacian, with incident weight sums on the diagonal and negatives of edge weights off the diagonal, using zero for a missing edge. Let $M_{\sigma,r}$ be the matrix obtained by deleting the row and column of $r$. Prove that $\overline{G}$ has an odd spanning tree if and only if
    $$
    \sum_{\sigma\colon V(G)\to\{-1,1\}}
      \left(\prod_{v\in V(G)}\sigma(v)\right)\det M_{\sigma,r}>0.
    $$
    The Lean target labels the vertices and takes the first vertex as $r$.

## Source or original work

    Jingyu Zheng and Baoyindureng Wu, Odd spanning trees of a graph, arXiv preprint, 2025. Section Five, item One, on printed page seventeen of the first arXiv version.

## Definitions and assumptions

    The graph $G$ is finite, undirected and simple. Every pair of vertices is joined by a path in $G$. The diameter is the maximum, over all vertex pairs, of the length of a shortest path in $G$. The inequality $\operatorname{diam}(G)\ge 3$ means that there are distinct, nonadjacent vertices with no common neighbor. The order of $G$ is unrestricted.
