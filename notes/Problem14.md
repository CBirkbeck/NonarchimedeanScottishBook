# Problem 14. A perfectoid completion need not come from an APF extension

**The answer is no for every prime $p$.** Take $L=\overline{\mathbf Q}_p$ with the extension of the $p$-adic norm. Its completion is $\mathbf C_p$, which is perfectoid. The obstruction to arithmetic profiniteness already occurs at upper numbering depth zero.

## The definition and the obstruction

Write $F=\mathbf Q_p$ and $G_F=\operatorname{Gal}(\overline F/F)$. Given $F\subseteq E\subseteq\overline F$, put $G_E=\operatorname{Gal}(\overline F/E)$. Following [Wintenberger, §1.2.1](https://www.numdam.org/item/10.24033/asens.1440.pdf#page=5), $E/F$ is arithmetically profinite (APF) if $G_F^u G_E$ is open in $G_F$ for every real $u\geq -1$. The filtration is in the upper numbering. The [original question](https://scripts.mit.edu/~kedlaya/wiki/index.php?title=The_Nonarchimedean_Scottish_Book#Problem_14) allows arbitrary infinite algebraic extensions. In particular, it imposes no condition on the residue degree.

At $u=0$ the group $G_F^0$ is inertia $I_F$. The product $I_F G_E$ fixes $E\cap F^{\mathrm{ur}}$ pointwise. If it is open, the fixing subgroup of this intersection is also open, so the intersection is finite over $F$ by infinite Galois theory.

For $E=L$ the intersection is all of $F^{\mathrm{ur}}$, which contains unramified extensions of every positive degree. This proves both that $L/F$ is infinite and that it fails the APF condition. Equivalently, $G_L$ is trivial and $I_F$ has infinite index, since its quotient in $G_F$ is $\widehat{\mathbf Z}$. The residue field of $L$ is an algebraic closure of $\mathbf F_p$.

The completion $\mathbf C_p$ is algebraically closed, complete and ultrametric with $|p|<1$. Every element of its valuation ring has a $p$-th root there, and the norms $|p|^{1/n}$ of the $n$-th roots of $p$ approach $1$ from below. Hence it is perfectoid.

## Lean statements

`ScottishFourteen.IsArithmeticallyProfinite` in [Fourteen.lean](../LocalPerfectoid/Fourteen.lean) uses the pointwise product in Wintenberger’s definition, with Tau Ceti’s absolute upper ramification groups. In characteristic zero the algebraic closure is a separable closure.

- `finite_unramified_part` proves the necessary finiteness condition for intermediate fields of a local field whose algebraic closure is Galois.
- `not_apf_top` proves failure directly from non-openness of inertia at zero.
- [`completion_perfectoid`](../LocalPerfectoid/FourteenCompletion.lean) uses the completion of `PadicAlgCl p` for its spectral norm, which is Mathlib’s definition of the field of $p$-adic complex numbers.
- `problem14` gives the counterexample, including infinite degree and the infinite residue field. `converse_false` negates the proposed implication by taking the identity embedding of the algebraic closure.

The counterexample answers the question as stated. Its unramified part is infinite, so it does not address a variant restricted to totally ramified extensions.
