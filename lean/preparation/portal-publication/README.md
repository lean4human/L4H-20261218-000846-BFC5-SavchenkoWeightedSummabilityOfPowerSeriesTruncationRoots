# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Savchenko’s Conjecture 1 on weighted summability of power series truncation roots

## Original statement

    Show that for every real exponent $\alpha\ge 0$, the following equivalence holds.
    
    $$
    \sum_{n=m}^{\infty} n^\alpha\theta_n<\infty
    \quad\Longleftrightarrow\quad
    f=1\ \text{and}\ \sum_{k=1}^{\infty} k^{\alpha+1}f_k<\infty.
    $$

## Source or original work

    S. V. Savchenko, On finite sections of power series and infinite non-negative matrices, arXiv:2612.17583v1 (10 December 2026), Section 4, Conjecture 1, page 11.

## Definitions and assumptions

    Let $(f_k)_{k\ge 1}$ be a summable sequence of nonnegative real numbers with infinitely many positive terms. Write $f$ for its sum and $m$ for the first index with a positive coefficient.
    
    $$
    f=\sum_{k=1}^{\infty} f_k\le 1,\qquad m=\min\{k\ge 1:f_k>0\}.
    $$
    
    For each $n\ge m$, let $1+\theta_n$ be the unique positive real solution obtained by setting the truncation through index $n$ equal to one. The displacement $\theta_n$ satisfies
    
    $$
    \sum_{k=1}^{n} f_k(1+\theta_n)^k=1,\qquad \theta_n>0.
    $$
