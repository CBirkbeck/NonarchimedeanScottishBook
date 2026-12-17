module

public import LocalPerfectoid.Questions.Q02.GraphComparison
import Mathlib.Tactic.Ring

/-!
# Cancellation on finite polynomials at the toric boundary

On the overlap the denominator has norm 1 and the numerator has norm
at most 1. No nonzero constant lies in the graph ideal, as the coefficients
of a putative quotient would have nondecreasing norms and tend to zero.
On the source side clearing a power of the denominator reduces any
polynomial to a constant. This proves the kernel test for finite polynomials.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Graph

open MvPowerSeries TauCeti.Huber Filter Topology

variable {R T : Type*} [NormedCommRing R] [NormedCommRing T]
  [IsUltrametricDist R] [IsUltrametricDist T]

def const (R : Type*) [NormedCommRing R] [IsUltrametricDist R] : R →+* Series R :=
  (gauss R).toRingHom.comp (weightedC _ isWeightFamily_one_weight)

def indet (R : Type*) [NormedCommRing R] [IsUltrametricDist R] : Series R :=
  gauss R (weightedX _ isWeightFamily_one_weight 0)

theorem gauss_relation (t s : R) : gauss R (relation t s) =
    const R t - const R s * indet R := by
  rw [relation, map_sub, map_mul]
  rfl

theorem onSeries_const {φ : R →+* T} (hc : Continuous φ) (a : R) :
    onSeries hc (const R a) = const T (φ a) := by
  change onSeries hc (gauss R (weightedC _ isWeightFamily_one_weight a)) = _
  rw [onSeries_comm, extend, weightedMap_weightedC]
  rfl

private def ix (n : ℕ) : Fin 1 →₀ ℕ := Finsupp.single 0 n

/-- The constant subring embeds in the boundary graph quotient. -/
theorem constant_cancel [NormMulClass T] {v w : T} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ = 1)
    {a : T} (h : gauss T (relation v w) ∣ const T a) : a = 0 := by
  obtain ⟨q, hq⟩ := h
  have he := congrArg (fun z : Series T ↦ z.val) hq
  change (const T a).val = (gauss T (relation v w)).val * q.val at he
  rw [show (const T a).val = C a by
        change (restrictedMvPowerSeriesGaussEquiv (weightedC _ _ a) : Series T).val = _
        rw [coe_restrictedMvPowerSeriesGaussEquiv, coe_weightedC],
      show (gauss T (relation v w)).val = _ from relation_coe v w, sub_mul, mul_assoc] at he
  let b := fun n ↦ coeff (ix n) q.val
  have hmono : Monotone (fun n ↦ ‖b n‖) := by
    apply monotone_nat_of_le_succ
    intro n
    have E := congrArg (coeff (ix (n + 1))) he
    have hn : ix (n + 1) ≠ 0 := by
      intro hn
      have he' := congrArg (fun d : Fin 1 →₀ ℕ ↦ d 0) hn
      simp [ix] at he'
    rw [coeff_C_of_ne_zero hn, map_sub, coeff_C_mul, coeff_C_mul,
        show ix (n + 1) = Finsupp.single 0 1 + ix n by
          rw [Nat.add_comm]; exact Finsupp.single_add _ _ _,
        MvPowerSeries.X, coeff_add_monomial_mul, one_mul] at E
    have HE : v * b (n + 1) = w * b n := by
      simpa only [b, ix, Finsupp.single_add, add_comm] using sub_eq_zero.mp E.symm
    have H := congrArg norm HE
    rw [norm_mul, norm_mul, hw, one_mul] at H
    exact H.ge.trans (mul_le_of_le_one_left (norm_nonneg _) hv)
  have hz : Tendsto b atTop (𝓝 0) := by
    have H := isRestricted_iff_isRestricted_one.mpr q.property
    rw [isRestricted_iff_coeff] at H
    have hi : Function.Injective ix := Finsupp.single_injective 0
    rw [← Nat.cofinite_eq_atTop]
    exact H.comp hi.tendsto_cofinite
  have h0 : ‖b 0‖ ≤ ‖(0 : T)‖ := le_of_tendsto_of_tendsto' tendsto_const_nhds hz.norm
    (fun n ↦ hmono (Nat.zero_le n))
  have hb : coeff 0 q.val = 0 := by
    rw [norm_zero, norm_le_zero_iff] at h0
    simpa [b, ix] using h0
  have H := congrArg (coeff 0) he
  simpa [map_sub, coeff_C_mul, coeff_zero_X_mul, hb] using H

/-- Series represented by a polynomial with arbitrary coefficients in R. -/
inductive PolynomialPart (R : Type*) [NormedCommRing R] [IsUltrametricDist R] :
    Series R → Prop where
  | constant (a : R) : PolynomialPart R (const R a)
  | shift {x} : PolynomialPart R x → PolynomialPart R (x * indet R)
  | add {x y} : PolynomialPart R x → PolynomialPart R y → PolynomialPart R (x + y)

private theorem clear (t s : R) {x : Series R} (hx : PolynomialPart R x) :
    let π := Ideal.Quotient.mk (Ideal.span {gauss R (relation t s)})
    ∃ (n : ℕ) (a : R), π x * π (const R s) ^ n = π (const R a) := by
  let π := Ideal.Quotient.mk (Ideal.span {gauss R (relation t s)})
  have eq : π (const R s) * π (indet R) = π (const R t) := by
    have h : π (gauss R (relation t s)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have h' := (congrArg π (gauss_relation t s)).symm.trans h
    rw [map_sub, map_mul] at h'
    exact (sub_eq_zero.mp h').symm
  change ∃ (n : ℕ) (a : R), π x * π (const R s) ^ n = π (const R a)
  induction hx with
  | constant a => exact ⟨0, a, by simp⟩
  | @shift x _ ih =>
    obtain ⟨n, a, ha⟩ := ih
    refine ⟨n + 1, a * t, ?_⟩
    rw [map_mul, pow_succ, map_mul, map_mul, ← ha, ← eq]
    ring
  | @add x y _ _ ih ih' =>
    obtain ⟨m, a, ha⟩ := ih
    obtain ⟨n, b, hb⟩ := ih'
    refine ⟨m + n, a * s ^ n + b * s ^ m, ?_⟩
    simp only [map_add, map_mul, map_pow, pow_add, ← ha, ← hb]
    ring

theorem polynomial_cancel [NormMulClass T] {φ : R →+* T} (hc : Continuous φ)
    (hi : Function.Injective φ) {t s : R} (h : t = 1 ∨ s = 1)
    (ht : ‖φ t‖ ≤ 1) (hs : ‖φ s‖ = 1) {x : Series R} (hx : PolynomialPart R x)
    (hd : gauss T (relation (φ t) (φ s)) ∣ onSeries hc x) :
    gauss R (relation t s) ∣ x := by
  let u := gauss R (relation t s)
  let v := gauss T (relation (φ t) (φ s))
  let π := Ideal.Quotient.mk (Ideal.span {u})
  let τ := Ideal.Quotient.mk (Ideal.span {v})
  have he : onSeries hc u = v := by
    dsimp only [u, v]
    rw [onSeries_comm, extend_relation]
  have hu : IsUnit (π (const R s)) := by
    rcases h with rfl | rfl
    · apply IsUnit.of_mul_eq_one (π (indet R))
      have hz : π u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_singleton _))
      have h' := (congrArg π (gauss_relation (1 : R) s)).symm.trans hz
      rw [map_one, map_sub, map_one, map_mul] at h'
      exact (sub_eq_zero.mp h').symm
    · rw [map_one, map_one]
      exact isUnit_one
  obtain ⟨n, a, ha⟩ := clear t s hx
  have hτ : τ (onSeries hc x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
  have he' := congrArg (Square.reduce (onSeries hc) he) ha
  simp only [map_mul, map_pow] at he'
  have hz : τ (const T (φ a)) = 0 := by
    change τ (onSeries hc x) * τ (onSeries hc (const R s)) ^ n =
      τ (onSeries hc (const R a)) at he'
    rwa [hτ, zero_mul, onSeries_const hc a, eq_comm] at he'
  have ha0 := constant_cancel ht hs (Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  have : a = 0 := hi (by rw [ha0, map_zero])
  rw [this, map_zero, map_zero] at ha
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact (hu.pow n).mul_left_inj.mp (ha.trans (zero_mul _).symm)

end ScottishBook.Question02.Graph
end
end
