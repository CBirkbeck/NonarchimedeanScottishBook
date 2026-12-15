# Quantitative nilpotent approximation for Kummer extensions

This is an elementary variant of [Fresnel and de Mathan, *Algèbres L¹ p-adiques*, pp. 230–236](https://www.numdam.org/article/BSMF_1978__106__225_0.pdf#page=7). It proves the instance $b=1/p+1/p^2$ of [Lemma 1](review/Problem20.md#2-a-quantitative-fourier-input) needed for the application. [FourierApprox.lean](../LocalPerfectoid/Questions/Q20/FourierApprox.lean) proves the construction and the product estimate for $d=p^3+1$, working in the algebraic closure of $\mathbf Q_p$. It needs no density theorem about the Fourier kernel. The shifts in the construction make each coefficient eventually constant. A single congruence condition on units then suffices in the descent from the Kummer tower.

## Truncated cyclotomic products

Write $v(p)=1$, $c=1/(p-1)$, $a_s=c p^{1-s}$ and $H_s=\mu_{p^s}$ for $s\ge0$, with $D_s=H_s\setminus H_{s-1}$ for $s>0$. Every element of $D_s$ has distance of valuation $a_s$ from 1. Indeed the distances are equal by taking powers prime to $p$, and their product is $\Phi_{p^s}(1)=p$. The product of distances from any $\gamma\in H_s$ to the other elements of $H_s$ has valuation $s$ by differentiation of $X^{p^s}-1$. For $\gamma\in D_s$ the product restricted to the other elements of $D_s$ has valuation $s-c$, since the omitted product is $\gamma^{p^{s-1}}-1$.

For $r<s$, choose an integer $1\le b <p^r$. Let $E\subset D_s$ consist of exactly $b$ elements in each fibre of $\alpha\mapsto\alpha^{p^r}$ onto $D_{s-r}$. Write $\delta=b/p^r$, $\lambda=1-\delta$. Define
$$
 F(X)=\prod_{\alpha\in D_s\setminus E}\frac{X-\alpha}{1-\alpha}.
$$
Its degree is $\lambda\varphi(p^s)$ and all coefficient valuations are at least $-\lambda$. Its value at 1 is 1. The following bounds hold.

* If $\gamma\in D_l$ and $l<s$, then $v(F(\gamma)-1)\ge a_l-a_s>0$ by the estimate on each factor.
* If $l>s$, each factor gives $a_l-a_s$, hence $v(F(\gamma))=-\lambda(1-p^{s-l})$.
* If $l=s$, then $v(F(\gamma))\ge\lambda(s-r-1-c)$. For $b=1$ the improved bound $\lambda(s-1-c)+r\delta$ holds.

To prove the last assertion suppose $\gamma\in E$, since otherwise $F(\gamma)=0$. In the other fibres the sum of the valuations of the distances from $\gamma$ to all omitted roots is exactly $\delta(s-r-c)$. This follows by raising both roots to $p^r$, which multiplies the distance valuation by $p^r$, and applying the calculation for $D_{s-r}$. The contribution of the other omitted roots in the same fibre is at most $r$, by the calculation for $H_r$ after division by $\gamma$. It is zero if $b=1$. Subtracting these contributions and $\lambda$ from $s-c$ gives the two bounds.

## Initial phase

Fix $\xi\in D_1$. Start with
$$
P_2(X)=p^{-2}\sum_{i=0}^{p^2-1}(\xi^{-i}-1)X^i.
$$
Its values on $H_2$ are $\mathbf 1_{\xi}-\mathbf 1_1$. For $s=3,\ldots,N_0$, multiply successively by the factor above with $r=2$ and $b=1$. Set $\lambda_0=1-p^{-2}$. The coefficient valuations at level $N_0$ are at least $-\lambda_0 N_0-2$. Each of the two specified nonzero values on $H_2$ changes by an element of valuation at least $c-a_3=1/p+1/p^2$.

For $\gamma\in D_l$ with $3\le l\le N_0$, the geometric sum gives
$$
 v(P_2(\gamma)) = -2+c+(p^2-2)a_l.
$$
Indeed the common numerator $\gamma^{p^2}-1$ has valuation $p^2a_l$ and the difference of the two reciprocal denominators has valuation $c-2a_l$. By the preceding bounds the value after multiplication has valuation at least
$$
 -2+c+(p^2-2)a_l
 -\lambda_0\sum_{s=3}^{l-1}(1-p^{s-l})
 +\lambda_0(l-1-c)+2p^{-2}
 = c-a_l\ge c-a_3.
$$

## Later phases

For $j\ge1$ set
$$
 r_j=3+j,\qquad \lambda_j=1-p^{-2}+p^{-3}-p^{-(3+j)}.
$$
Thus $b_j=(1-\lambda_j)p^{r_j}$ is a positive integer and $\lambda_j$ increases strictly to $1-(p-1)/p^3$. Choose strictly increasing $N_j$ in advance with $N_{j-1}\ge r_j+j$ and
$$
 (\lambda_j-\lambda_{j-1})N_{j-1}
   \ge 2+j+\lambda_j(r_j+j+c).
$$
At each $s=N_{j-1}+1,\ldots,N_j$ multiply by $F(X^{p^j})$, where $F$ has level $s-j$ and parameters $r_j,b_j$. Its degree is at most $\varphi(p^s)$, so $\deg P_{N_j}<p^{N_j}$ for the accumulated polynomial. Its coefficient valuations are at least $-2-\lambda_j N_j$. Values at $H_j$ stay fixed and the valuations at $H_{N_{j-1}}$ are unchanged.

For $\gamma\in D_l$, $N_{j-1}<l\le N_j$, use the old coefficient bound and the estimates on the factors belonging to this phase. New factors below $l$ cost at most $\lambda_j$ each. The resulting valuation is at least
$$
 -2-\lambda_{j-1} N_{j-1}-\lambda_j(l-1-N_{j-1})
    +\lambda_j(l-j-r_j-1-c)\ge j.
$$

## Conclusion

Use compatible generators to identify $H_s$ with $p^{-s}\mathbf Z/\mathbf Z$, with $\xi$ corresponding to $1/p$. Let $a_j$ have coefficient $P_{N_j}(\gamma)$ at $\gamma\in H_{N_j}$ and zero elsewhere. The coefficients lie in $\mathbf Q(\mu_{p^{N_j}})$ itself. They differ from the target $\delta_{1/p}-1$ by elements of valuation at least $1/p+1/p^2$. The arrays are Cauchy in coefficient norm. Indeed for fixed $C$, only the finitely many levels added before phase $\lceil C\rceil$ can have valuation below $C$, and they are fixed once the shift reaches their largest index. On the other hand for every character the finite Fourier sum is $p^{N_j}$ times a coefficient of $P_{N_j}$ by orthogonality. Thus
$$
 v(\widehat a_j(\chi))\ge \frac{p-1}{p^3}N_j-2.
$$
For any integer $d>p^3/(p-1)$, products of $d$ conjugates twisted independently by characters have every coefficient of valuation at least $((p-1)d/p^3-1)N_j-2d$ by finite inversion. This tends to infinity and is uniform over the choices. The argument includes $p=2$.

The [integral approximation proof](Problem20Integral.md) applies this estimate to a pair of compatible Kummer towers.
