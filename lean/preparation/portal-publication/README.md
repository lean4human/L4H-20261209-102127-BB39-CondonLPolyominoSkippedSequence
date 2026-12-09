# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Condon–Dugan–Goldman–Williams conjecture on the L n-omino instance sequence

## Original statement

    Is the instance sequence of the L $n$-omino equal to $S(n,1,2)$ for every integer $n\ge 3$? In other words, does $a_{L_n,N}=s_N$ hold for every integer $n\ge 3$ and every positive integer $N$, where $(s_k)_{k\ge 1}=S(n,1,2)$? The paper singles out the pentomino case $n=5$.

## Source or original work

    D. M. Condon, Eli B. Dugan, Laney M. Goldman and Emily R. Williams. Polyomino Density. arXiv:2608.29231v1 (29 August 2026). DOI 10.48550/arXiv.2608.29231. §6.3, “Complements to Sequences of Skipped Numbers”, p. 28, second paragraph, “we suspect that the instance sequence for the L n-omino is S(n, 1, 2) in general.” Definitions in §§1, 2.1 and 4.4.

## Definitions and assumptions

    Represent a unit square by the integer coordinates of its lower-left corner. The fixed L shape is
    $$L_n=\{(i,0):i\in\mathbb Z,\ 0\le i\le n-2\}\cup\{(0,1)\}.$$
    The number $a_{L_n,N}$ is the minimum cardinality of a finite nonempty board $P\subset\mathbb Z^2$ connected by horizontal and vertical unit steps within $P$ and containing at least $N$ distinct translates of $L_n$. Count a copy once for each translation vector $v\in\mathbb Z^2$ with $L_n+v\subseteq P$. The orientation is fixed and copies may overlap.
    
    The sequence $S(n,1,2)$ has $s_1=n$. For each $k>1$, set $s_k=s_{k-1}+1$ if $s_i=k$ for some $1\le i<k$, and $s_k=s_{k-1}+2$ otherwise.
