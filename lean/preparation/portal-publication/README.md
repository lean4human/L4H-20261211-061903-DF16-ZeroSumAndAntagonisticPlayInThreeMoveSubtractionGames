# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Zero-sum scoring and antagonistic play in three-move subtraction games

## Original statement

    Let $s_3,s_2,s_1$ be positive integers with $s_3<s_2<s_1$, and let $S=\{s_3,s_2,s_1\}$ be the subtraction set. Suppose that $s_2\le 2s_3$ or $s_1\ge s_2+s_3$. Is it true that for every nonnegative integer heap size $h$,
    $$
    o_{\mathrm{zs}}(h)=o^1_{\mathrm{AvA}}(h)-o^2_{\mathrm{AvA}}(h)?
    $$
    Here $o_{\mathrm{zs}}(h)$ is the zero-sum scoring value. The terms $o^1_{\mathrm{AvA}}(h)$ and $o^2_{\mathrm{AvA}}(h)$ are the cumulative payoffs of the first and second players, respectively, when both use antagonistic tie-breaking. Their difference is taken in $\mathbb{Z}$.

## Source or original work

    Anjali Bhagat, Tanmay Kulkarni, Urban Larsson and Divya Murali. Tie-breaking in self interest cumulative subtraction games. Version two of the arXiv preprint, January 2026. Conjecture Sixteen in Section Five on page twelve.

## Definitions and assumptions

    Two players alternate removing tokens from a single heap. At heap size $h$, the legal moves are $S(h)=\{s\in S\mid s\le h\}$. When $S(h)=\varnothing$, the zero-sum value is $0$ and the antagonistic payoff pair is $(0,0)$.
    
    For a nonterminal heap, the zero-sum value from the perspective of the player to move is
    $$
    o_{\mathrm{zs}}(h)=\max_{s\in S(h)}\bigl(s-o_{\mathrm{zs}}(h-s)\bigr).
    $$
    
    For antagonistic play, let $(a_s,b_s)$ be the continuation payoff pair at heap $h-s$, in the order of the next player to move and that player's opponent. Moving by $s$ gives the candidate pair $(s+b_s,a_s)$ in the current player and opponent order. The current player maximizes the first coordinate and, among moves attaining that maximum, minimizes the second coordinate. Both players use this rule at every heap. At the initial heap the coordinates are in first and second player order.
