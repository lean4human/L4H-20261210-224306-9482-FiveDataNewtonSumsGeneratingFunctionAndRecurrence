# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Generating function and recurrence for positive coefficients of five-data Newton sums

## Original statement

    For the five-data sequence $a(k)$ defined below, prove that its shifted ordinary generating function satisfies the following identity in $\mathbb{Q}[[X]]$.
    
    $$
    F(X)=\frac{1-X(1+X)^4}{(1-X)(2-(1+X)^5)}.
    $$
    
    Prove also that for every integer $n\ge1$ the following recurrence holds.
    
    $$
    \begin{aligned}
    a(n+14)={}&7a(n+13)-a(n+12)-6a(n+11)+2a(n+10)-a(n+9)\\
    &+4a(n+8)+a(n+7)+4a(n+5)+2a(n+4)-a(n+3)\\
    &-5a(n+2)-4a(n+1)-a(n).
    \end{aligned}
    $$

## Source or original work

    Gregory Gerard Wojnar, OEIS A301420 (2018), NAME, COMMENTS, OFFSET and FORMULA. The coefficient normalization uses equation (2) of the paper by G. G. Wojnar, D. S. Wojnar and L. Q. Brin.

## Definitions and assumptions

    Fix a positive integer $k$. Let the five variables be the normalized elementary symmetric variables $s_i=e_i/\binom{5}{i}$ for $1\le i\le5$. The monomial $\prod_{i=1}^{5}s_i^{m_i}$ has multiplicity vector $m$ and factor count $r$. Define
    
    $$
    M_k=\left\{(m_1,\ldots,m_5)\in\mathbb{Z}_{\ge0}^5:\ \sum_{i=1}^{5}i\,m_i=k\right\},
    \qquad r=\sum_{i=1}^{5}m_i.
    $$
    
    For $m\in M_k$ we have $r>0$. Define its normalized Girard–Waring coefficient and the positive coefficient sum by
    
    $$
    c(k,m)=\frac{k}{5r}(-1)^{k+r}
           \frac{r!}{\prod_{i=1}^{5} m_i!}
           \prod_{i=1}^{5}\binom{5}{i}^{m_i},
    \qquad a(k)=\sum_{\substack{m\in M_k\\ c(k,m)>0}}c(k,m).
    $$
    
    Each monomial contributes separately, before data values are substituted. For the offset-one sequence, set $F(X)=\sum_{k\ge1}a(k)X^{k-1}$. The expanded and factored denominators printed in A301420 agree by $X^6+4X^5+5X^4-5X^2-6X+1=(1-X)(2-(1+X)^5)$.
