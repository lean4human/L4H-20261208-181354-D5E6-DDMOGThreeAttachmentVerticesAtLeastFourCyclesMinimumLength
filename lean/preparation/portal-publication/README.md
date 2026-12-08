# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum common cycle length with three attachment vertices and at least four directed cycles

## Original statement

    For each integer $p\ge 4$, let $p\overrightarrow{C_L}$ be the disjoint union of $p$ directed cycles of common length $L\ge 3$. Call $L$ feasible if this union can be attached by the unshifted weighted sum to some finite difference distance magic oriented base with its given difference distance magic labeling, with exactly three base vertices incident to the added arcs and with the combined labeling still difference distance magic.
    
    Determine the least feasible $L$ for every $p\ge 4$. Prove that it equals $3$ when $4\mid p$ or when $p$ is odd and $p\ge 7$, and equals $4$ when $p=5$ or $p\equiv 2\pmod 4$. In each case the stated length must be attained, and every feasible length must be at least that large.

## Source or original work

    Question 1.10 of arXiv:2611.10196v1 with $s=3$ and $p\ge 4$. Definitions 1.1–1.2 and 1.4–1.5 govern the weights, labels and attachments. Corollary 2.3 determines the minimum at $p=4$.

## Definitions and assumptions

    The base may have any finite order $n$ and any given difference distance magic labeling $g$ bijective onto $\{1,\ldots,n\}$. The cycle vertices have a bijective labeling $h$ onto $\{n+1,\ldots,n+pL\}$, and the combined labeling keeps $g$ on the base. The weight of a vertex is the sum of its incoming neighbors’ labels minus the sum of its outgoing neighbors’ labels. Within a directed cycle, the internal weight $w(x)$ of $x$ is its predecessor’s label minus its successor’s label. For each $a>0$, internal weight $+a$ adds an arc from $x$ to the base vertex labeled $a$, and weight $-a$ adds an arc in the reverse direction. All nonzero weight magnitudes are at most $n$, and exactly three distinct magnitudes occur.
    
    Equivalently, feasibility requires some $n$ and $h$ as above with $\sum_{x:w(x)=a}h(x)=\sum_{x:w(x)=-a}h(x)$ for every used magnitude $a$. These are sums of the actual labels, including the offset $n$. An edgeless base of order $n$ realizes any such balanced labeling.
