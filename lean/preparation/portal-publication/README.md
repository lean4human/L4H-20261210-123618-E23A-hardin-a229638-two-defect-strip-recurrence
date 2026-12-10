# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The empirical recurrence for Hardin’s two-defect three-colour strips (OEIS A229638)

## Original statement

    For each positive integer $n$, let $a(n)$ be the number of $2\times n$ arrays over $\{0,1,2\}$ with exactly two monochromatic bonds and with colours first introduced in the order $0,1,2$ when the cells are read in row-major order. Does the empirical recurrence hold for every integer $n\ge 7$?
    
    $$
    a(n)=6a(n-1)-6a(n-2)-16a(n-3)+12a(n-4)+24a(n-5)+8a(n-6).
    $$

## Source or original work

    R. H. Hardin, The On-Line Encyclopedia of Integer Sequences, A229638 (entry dated 27 September 2013). OEIS A229638, FORMULA, first line beginning “Empirical: a(n)”. NAME defines the arrays and OFFSET is 1,2. TrureTuring issue #30838 registers the recurrence for n ≥ 7, the first index with six positive predecessors.

## Definitions and assumptions

    Each pair of consecutive columns is joined by four bonds, two horizontal and two diagonal. These are all the bonds. Row-major order reads the top row from left to right, then the bottom row from left to right. At each cell, every smaller colour must already have appeared. An array may use fewer than three colours. The recurrence is interpreted over $\mathbb{Z}$.
