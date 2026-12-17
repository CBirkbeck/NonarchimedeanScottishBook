module

public import LocalPerfectoid.Questions.Q30.Monic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Preparation of a strict perturbation of a monic polynomial

Divide the error against the original polynomial and use its quotient
in a contraction. The resulting unit and the correction to the polynomial
are both controlled by the norm of the perturbation.
-/

public section
namespace ScottishThirty.Disc.IntegralMonic
open scoped NNReal

variable {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]
    [CompleteSpace R] {P : Polynomial R} (hP : IntegralMonic P)

private theorem correction (e : Series R) (h : ‖e‖ < 1) :
    ∃ y : Series R, 1 - hP.quot (e * y) = y ∧ ‖y‖ ≤ 1 := by
  let T (x : Series R) := 1 - hP.quot (e * x)
  let r : ℝ≥0 := ⟨‖e‖, norm_nonneg _⟩
  have ht : ContractingWith r T := by
    refine ⟨show (‖e‖ : ℝ) < 1 from h, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (1 - hP.quot (e * x)) (1 - hP.quot (e * y)) ≤ ‖e‖ * dist x y
    rw [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev, ← map_sub, ← mul_sub,
      dist_eq_norm]
    exact (hP.norm_quot_le _).trans (norm_mul_le _ _)
  let y := ContractingWith.fixedPoint T ht
  have hy : 1 - hP.quot (e * y) = y := ht.fixedPoint_isFixedPt
  refine ⟨y,hy,?_⟩
  by_contra! hlarge
  have hq : ‖hP.quot (e * y)‖ < ‖y‖ :=
    (hP.norm_quot_le _).trans_lt ((norm_mul_le _ _).trans_lt
      (mul_lt_of_lt_one_left (zero_lt_one.trans hlarge) h))
  have hb := IsUltrametricDist.norm_add_le_max (1 : Series R) (-hP.quot (e * y))
  rw [← sub_eq_add_neg,hy,norm_one,norm_neg] at hb
  exact (lt_irrefl _) (hb.trans_lt (max_lt hlarge hq))

include hP in
/-- Multiplication by a unit congruent to one takes the perturbed series
to a monic polynomial of unchanged degree. Both error estimates are
independent of the degree. -/
theorem prepare_unit (g : Series R) (h : ‖g - poly P‖ < 1) :
    ∃ (Q : Polynomial R) (u : (Series R)ˣ),
      IntegralMonic Q ∧ Q.natDegree = P.natDegree ∧ g * (u : Series R) = poly Q ∧
      ‖(u : Series R) - 1‖ ≤ ‖g - poly P‖ ∧ ‖poly Q - poly P‖ ≤ ‖g - poly P‖ := by
  let e := g - poly P
  obtain ⟨y,hy,hy'⟩ := hP.correction e h
  have he : ‖e * y‖ ≤ ‖e‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy')
  have hq := (hP.norm_quot_le (e * y)).trans he
  have hu : IsUnit y := hy ▸ isUnit_one_sub_of_norm_lt_one (hq.trans_lt h)
  have hd : (hP.rem (e * y)).degree < P.degree := by
    let : Nontrivial R := hP.distinguished.nontrivial
    rw [Polynomial.degree_eq_natDegree hP.monic.ne_zero]
    exact hP.degree_rem _
  refine ⟨P + hP.rem (e * y), hu.unit, ⟨hP.monic.add_of_left hd,?_⟩,
    Polynomial.natDegree_add_eq_left_of_degree_lt hd, ?_, ?_, ?_⟩
  · intro i
    rw [Polynomial.coeff_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hP.bound i) (((hP.coeff_rem_le _ i).trans he).trans h.le))
  · rw [hu.unit_spec, map_add]
    have hg : g = poly P + e := (add_sub_cancel _ _).symm
    rw [hg,add_mul]
    conv_lhs => rhs; rw [← hP.division (e * y)]
    rw [← add_assoc,← mul_add]
    rw [show y + hP.quot (e * y) = 1 from (sub_eq_iff_eq_add.mp hy).symm,mul_one]
  · rw [hu.unit_spec,norm_sub_rev,show 1 - y = hP.quot (e * y) from
      sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact sub_eq_iff_eq_add.mp hy)]
    exact hq
  · rw [map_add,add_sub_cancel_left]
    exact (hP.norm_rem_le _).trans he

include hP in
theorem prepare (g : Series R) (h : ‖g - poly P‖ < 1) :
    ∃ Q : Polynomial R, IntegralMonic Q ∧ Q.natDegree = P.natDegree ∧ g ∣ poly Q := by
  obtain ⟨Q,u,hQ,hd,he,_⟩ := hP.prepare_unit g h
  exact ⟨Q,hQ,hd,u,he.symm⟩

include hP in
/-- Divisibility in the disc ring detects equality of monic polynomials
of the same degree when the divisor has integral coefficients. -/
theorem eq_of_disc_dvd {Q : Polynomial R} (hm : Q.Monic)
    (hd : Q.natDegree = P.natDegree) (h : poly P ∣ poly Q) : Q = P := by
  let : Nontrivial R := hP.distinguished.nontrivial
  have he : Q.degree = P.degree := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero,
      Polynomial.degree_eq_natDegree hP.monic.ne_zero,hd]
  have hl : (Q - P).degree < P.natDegree := by
    rw [← Polynomial.degree_eq_natDegree hP.monic.ne_zero]
    exact Polynomial.degree_sub_lt_right he hP.monic.ne_zero (hm.trans hP.monic.symm)
  apply sub_eq_zero.mp
  rw [← hP.rem_poly_of_degree_lt hl, hP.rem_eq_zero_iff_dvd, map_sub]
  exact dvd_sub h (dvd_refl _)

include hP in
theorem prepare_unique (g : Series R) (h : ‖g - poly P‖ < 1) :
    ∃! Q : Polynomial R, IntegralMonic Q ∧ Q.natDegree = P.natDegree ∧ g ∣ poly Q := by
  obtain ⟨Q,u,hQ,hd,he,_⟩ := hP.prepare_unit g h
  refine ⟨Q,⟨hQ,hd,u,he.symm⟩,?_⟩
  rintro T ⟨hT,ht,htg⟩
  apply hQ.eq_of_disc_dvd hT.monic (ht.trans hd.symm)
  have hq : poly Q ∣ g := ⟨↑u⁻¹, by rw [← he, mul_assoc, Units.mul_inv, mul_one]⟩
  exact hq.trans htg

end ScottishThirty.Disc.IntegralMonic
