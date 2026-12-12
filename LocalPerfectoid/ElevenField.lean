module

public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import TauCeti.Topology.Algebra.Valued.Integer
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Polynomial.GaussNorm
public import TauCeti.Algebra.Order.AbsoluteValue.FractionRing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.NormNum

@[expose] public section
namespace ScottishEleven
open Polynomial UniformSpace IsLocalRing
open scoped NormedField Valued

/-!
# Problem 11. A Gauss field with irrational radius and finite residue field

Take the completion of the rational function field over the 2-adic numbers
for a Gauss norm whose radius has no positive power in the value group.
Polynomials with the same nonzero norm attain it in the same degree. As
the residue field of the 2-adics has two elements, subtracting these
polynomials strictly decreases the norm. This gives the same residue field
after passing to fractions and completing.
-/

private theorem radius :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ m : ℕ, m ≠ 0 → ∀ c : ℚ_[2], r ^ m ≠ ‖c‖ := by
  let U (i : ℚ × ℕ) : Set ℝ := {((i.1 : ℝ) ^ (i.2 : ℝ)⁻¹)}ᶜ
  have hd : Dense (⋂ i, U i) := dense_iInter_of_isOpen
    (fun _ ↦ isOpen_compl_singleton) (fun _ ↦ dense_compl_singleton _)
  obtain ⟨r, ⟨hr, hr'⟩, hu⟩ :=
    hd.inter_open_nonempty _ isOpen_Ioo (Set.nonempty_Ioo.mpr (zero_lt_one : (0:ℝ) < 1))
  refine ⟨r, hr, hr', fun m hm c h ↦ ?_⟩
  obtain ⟨q, hq⟩ := Padic.padicNormE.is_rat c
  apply Set.mem_iInter.mp hu (q, m)
  change r = (q : ℝ) ^ (m : ℝ)⁻¹
  rw [← hq, ← h, Real.pow_rpow_inv_natCast hr.le hm]

private theorem padic_unit (x : ℚ_[2]) (hx : ‖x‖ = 1) : ‖x - 1‖ < 1 := by
  obtain ⟨q, hq⟩ := Padic.rat_dense 2 x zero_lt_one
  have hq1 : ‖(q : ℚ_[2])‖ = 1 :=
    (Padic.norm_eq_of_norm_sub_lt_left (hq.trans_eq hx.symm)).symm.trans hx
  have hd : (q.den : ℚ_[2]) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [Rat.cast_def, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hd)] at hq1
  have hodd : ¬2 ∣ q.den := by
    intro h
    have hn : (2 : ℕ) ∣ q.num.natAbs := by
      rw [← Int.natCast_dvd, ← Padic.norm_intCast_lt_one_iff, hq1]
      exact Padic.norm_natCast_lt_one_iff.mpr h
    have hh := Nat.dvd_gcd hn h
    rw [q.reduced.gcd_eq_one] at hh
    exact (by decide : ¬(2 : ℕ) ∣ 1) hh
  have hden : ‖(q.den : ℚ_[2])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr hodd)
  have hnum : ¬ (2 : ℤ) ∣ q.num := by
    intro h
    have hn : ‖(q.num : ℚ_[2])‖ < 1 :=
      Padic.norm_intCast_lt_one_iff.mpr (by exact_mod_cast h)
    exact (hq1.trans hden).not_lt hn
  have hq' : ‖(q : ℚ_[2]) - 1‖ < 1 := by
    rw [Rat.cast_def, div_sub_one hd, norm_div, hden, div_one,
      ← Int.cast_natCast, ← Int.cast_sub, Padic.norm_intCast_lt_one_iff]
    norm_num
    omega
  rw [← sub_add_sub_cancel x (q : ℚ_[2]) 1]
  exact (Padic.nonarchimedean _ _).trans_lt (max_lt hq hq')

section Gauss

variable {K : Type} [NontriviallyNormedField K]
  {r : ℝ} (hr : 0 < r) (hi : ∀ m : ℕ, m ≠ 0 → ∀ c : K, r ^ m ≠ ‖c‖)

include hr hi in
private theorem degree_unique {i j : ℕ} {a b : K}
    (h : ‖a‖ * r ^ i = ‖b‖ * r ^ j) (h' : 0 < ‖a‖ * r ^ i) : i = j := by
  have aux (n m : ℕ) (u v : K) (hn : n < m)
      (he : ‖u‖ * r ^ n = ‖v‖ * r ^ m) (hp : 0 < ‖v‖ * r ^ m) : False := by
    apply hi (m-n) (Nat.sub_ne_zero_of_lt hn) (u/v)
    have hv : ‖v‖ ≠ 0 := left_ne_zero_of_mul hp.ne'
    rw [norm_div, eq_div_iff hv, mul_comm]
    apply mul_right_cancel₀ (pow_ne_zero n hr.ne')
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn.le, ← he]
  exact le_antisymm (le_of_not_gt (fun hg ↦ aux j i b a hg h.symm h'))
    (le_of_not_gt (fun hg ↦ aux i j a b hg h (h'.trans_eq h)))

private abbrev G (r : ℝ) (p : K[X]) : ℝ :=
  p.gaussNorm (NormedField.toAbsoluteValue K) r

include hr hi in
private theorem norm_at_peak {i : ℕ} {a : K} {p : K[X]}
    (h : ‖a‖ * r ^ i = G r p) (hp : 0 < G r p) :
    ‖p.coeff i‖ = ‖a‖ := by
  obtain ⟨j, hj⟩ := exists_eq_gaussNorm (NormedField.toAbsoluteValue K) r p
  have eq : ‖a‖ * r ^ i = ‖p.coeff j‖ * r ^ j := h.trans hj
  have hij := degree_unique hr hi eq (hp.trans_eq h.symm)
  subst j
  exact mul_right_cancel₀ (pow_ne_zero i hr.ne') eq.symm

include hr hi in
private theorem gauss_cancel [IsUltrametricDist K]
    (hu : ∀ x : K, ‖x‖ = 1 → ‖x - 1‖ < 1)
    (p q : K[X]) (he : G r p = G r q) (hq : 0 < G r q) :
    G r (p-q) < G r q := by
  let v := NormedField.toAbsoluteValue K
  obtain ⟨i, hi'⟩ := exists_eq_gaussNorm v r (p-q)
  rw [coeff_sub] at hi'
  change G r (p-q) = ‖p.coeff i - q.coeff i‖ * r ^ i at hi'
  rw [hi']
  have hp : ‖p.coeff i‖ * r ^ i ≤ G r q := (le_gaussNorm v p hr.le i).trans_eq he
  have hq' : ‖q.coeff i‖ * r ^ i ≤ G r q := le_gaussNorm v q hr.le i
  by_cases hm : ‖q.coeff i‖ * r ^ i = G r q
  · have heq : ‖p.coeff i‖ = ‖q.coeff i‖ :=
      norm_at_peak hr hi (hm.trans he.symm) (hq.trans_eq he.symm)
    have hpos : 0 < ‖q.coeff i‖ := lt_of_le_of_ne (norm_nonneg _)
      (left_ne_zero_of_mul (hq.trans_eq hm.symm).ne').symm
    have h := hu (p.coeff i / q.coeff i) (by
      rw [norm_div, div_eq_one_iff_eq hpos.ne']
      exact heq)
    rw [div_sub_one (norm_pos_iff.mp hpos), norm_div, div_lt_one hpos] at h
    rw [← hm]
    exact mul_lt_mul_of_pos_right h (pow_pos hr _)
  · have hlt : ‖p.coeff i‖ * r ^ i < G r q := hp.lt_of_ne (by
      intro ht
      apply hm
      rw [norm_at_peak hr hi ht hq, ht])
    have hsub : ‖p.coeff i - q.coeff i‖ ≤ max ‖p.coeff i‖ ‖q.coeff i‖ := by
      rw [sub_eq_add_neg, ← norm_neg (q.coeff i)]
      exact IsUltrametricDist.norm_add_le_max _ _
    refine (mul_le_mul_of_nonneg_right hsub (pow_pos hr i).le).trans_lt ?_
    rw [max_mul_of_nonneg _ _ (pow_pos hr i).le]
    exact max_lt hlt (hq'.lt_of_ne hm)

end Gauss

private theorem fraction_unit {K E : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [NormedField E] [Algebra K[X] E] [IsFractionRing K[X] E]
    {r : ℝ} (hr : 0 < r) (hi : ∀ m : ℕ, m ≠ 0 → ∀ c : K, r ^ m ≠ ‖c‖)
    (hu : ∀ x : K, ‖x‖ = 1 → ‖x - 1‖ < 1)
    (hG : ∀ p : K[X], ‖algebraMap K[X] E p‖ = G r p)
    (x : E) (hx : ‖x‖ = 1) : ‖x - 1‖ < 1 := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective K[X] x
  have hne : algebraMap K[X] E q ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
  have hp := norm_pos_iff.mpr hne
  rw [norm_div, div_eq_one_iff_eq hp.ne', hG, hG] at hx
  rw [div_sub_one hne, norm_div, div_lt_one hp, ← map_sub, hG, hG]
  exact gauss_cancel hr hi hu p q hx (hp.trans_eq (hG _))

private theorem finite_residue {F : Type} [NormedField F] [IsUltrametricDist F]
    (hu : ∀ x : F, ‖x‖ = 1 → ‖x - 1‖ < 1) : Finite 𝓀[F] := by
  apply Finite.of_surjective (fun b : Bool ↦ if b then (1 : 𝓀[F]) else 0)
  intro x
  obtain ⟨u, rfl⟩ := residue_surjective (R := 𝒪[F]) x
  rcases (Valued.integer.mem_iff_norm_le_one.mp u.property).lt_or_eq with h | h
  · exact ⟨false, (Valued.integer.residue_eq_zero_iff_norm_lt_one.mpr h).symm⟩
  · refine ⟨true, ?_⟩
    change (1 : 𝓀[F]) = _
    rw [← map_one (residue 𝒪[F]), eq_comm,
      Valued.integer.residue_eq_residue_iff_norm_sub_lt_one]
    exact hu _ h

private theorem complete_residue {E : Type} [NontriviallyNormedField E]
    [IsUltrametricDist (Completion E)]
    (hu : ∀ x : E, ‖x‖ = 1 → ‖x - 1‖ < 1) : Finite 𝓀[Completion E] := by
  apply finite_residue (F := Completion E)
  intro x hx
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp Completion.denseRange_coe x 1 zero_lt_one
  rw [dist_eq_norm] at ha
  have h₁ : ‖x‖ = ‖-(a : Completion E)‖ :=
    IsUltrametricDist.norm_eq_of_add_norm_lt_max
      ((show ‖x + -(a : Completion E)‖ < 1 by simpa only [sub_eq_add_neg] using ha).trans_le ((le_of_eq hx.symm).trans
        (le_max_left _ _)))
  rw [norm_neg, Completion.norm_coe] at h₁
  have h₂ : ‖(a : Completion E) - 1‖ < 1 := by
    rw [← Completion.coe_one, ← Completion.coe_sub, Completion.norm_coe]
    exact hu _ (h₁.symm.trans hx)
  rw [← sub_add_sub_cancel x (a : Completion E) 1]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha h₂)

private theorem complete_field {K E : Type} [NontriviallyNormedField K]
    [NontriviallyNormedField E] [IsUltrametricDist E]
    (φ : K →+* E) (hφ : ∀ a : K, ‖φ a‖ = ‖a‖)
    (hu : ∀ x : E, ‖x‖ = 1 → ‖x - 1‖ < 1) (z : E) :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : IsUltrametricDist L)
      (_ : CompleteSpace L) (_ : NormedAlgebra K L) (y : L),
      Finite 𝓀[L] ∧ ‖y‖ = ‖z‖ := by
  let : NontriviallyNormedField (Completion E) :=
    .mk (by
      obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm E
      exact ⟨x, by rwa [Completion.norm_coe]⟩)
  have : IsUltrametricDist (Completion E) := by
    apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    intro x y
    induction x, y using Completion.induction_on₂ with
    | hp => apply isClosed_le <;> fun_prop
    | ih x y =>
      simpa only [← Completion.coe_add, Completion.norm_coe] using
        IsUltrametricDist.norm_add_le_max x y
  let ψ : K →+* Completion E := Completion.coeRingHom.comp φ
  let : Algebra K (Completion E) := ψ.toAlgebra
  let : NormedAlgebra K (Completion E) := ⟨by
    intro a x
    rw [Algebra.smul_def, norm_mul]
    change ‖(↑(φ a) : Completion E)‖ * _ ≤ _
    rw [Completion.norm_coe, hφ]⟩
  exact ⟨Completion E, inferInstance, inferInstance, inferInstance, inferInstance, z,
    complete_residue hu, Completion.norm_coe z⟩

private theorem gauss_field {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {r : ℝ} (hr : 0 < r) (hi : ∀ m : ℕ, m ≠ 0 → ∀ c : K, r ^ m ≠ ‖c‖)
    (hu : ∀ x : K, ‖x‖ = 1 → ‖x - 1‖ < 1) :
    ∃ (L : Type) (_ : NontriviallyNormedField L) (_ : IsUltrametricDist L)
      (_ : CompleteSpace L) (_ : NormedAlgebra K L) (y : L),
      Finite 𝓀[L] ∧ ‖y‖ = r := by
  let v := NormedField.toAbsoluteValue K
  have hv : IsNonarchimedean v := IsUltrametricDist.isNonarchimedean_norm (R := K)
  let : IsAbsoluteValue (gaussNorm v r : K[X] → ℝ) := gaussNorm_isAbsoluteValue hv hr
  let w := IsAbsoluteValue.toAbsoluteValue (gaussNorm v r : K[X] → ℝ)
  have hw : IsNonarchimedean w := isNonarchimedean_gaussNorm v hv hr.le
  let E := FractionRing K[X]
  let u := TauCeti.fractionRingAbsoluteValue E w
  let : NormedField E := u.toNormedField
  have he (x : K[X]) : ‖algebraMap K[X] E x‖ = gaussNorm v r x :=
    TauCeti.fractionRingAbsoluteValue_algebraMap E w x
  let φ : K →+* E := (algebraMap K[X] E).comp C
  have hφ (a : K) : ‖φ a‖ = ‖a‖ := by
    rw [RingHom.comp_apply, he, gaussNorm_C]
    rfl
  let : NontriviallyNormedField E := .mk (by
    obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm K
    exact ⟨φ a, by rwa [hφ]⟩)
  have : IsUltrametricDist E :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (TauCeti.isNonarchimedean_fractionRingAbsoluteValue E w hw)
  have h := complete_field φ hφ (fraction_unit hr hi hu he) (algebraMap K[X] E X)
  rw [he, ← monomial_one_one_eq_X, gaussNorm_monomial, map_one, one_mul, pow_one] at h
  exact h

/-- A complete extension of a nonarchimedean ground field, with finite
residue field and a topologically nilpotent element of irrational radius. -/
theorem exists_extension :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
      (L : Type) (_ : NontriviallyNormedField L) (_ : IsUltrametricDist L) (_ : CompleteSpace L)
      (_ : NormedAlgebra K L) (y : L), Finite 𝓀[L] ∧ 0 < ‖y‖ ∧ ‖y‖ < 1 ∧
      ∀ m : ℕ, m ≠ 0 → ∀ c : K, ‖y‖ ^ m ≠ ‖c‖ := by
  obtain ⟨r, hr, hr', hi⟩ := radius
  obtain ⟨L, hL, hU, hC, hA, y, hf, hy⟩ := gauss_field hr hi padic_unit
  refine ⟨ℚ_[2], inferInstance, inferInstance, inferInstance, L, hL, hU, hC, hA, y, hf, ?_⟩
  rw [hy]
  exact ⟨hr, hr', hi⟩

end ScottishEleven
