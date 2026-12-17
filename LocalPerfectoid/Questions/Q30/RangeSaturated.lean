module

public import LocalPerfectoid.Questions.Q30.RangeImage
public import LocalPerfectoid.Questions.Q30.LowCancel
public import LocalPerfectoid.Questions.Q30.SeriesTest

/-!
# Contraction of principal ideals away from the zero section

Test the disc series over the domain of formal power series in all
the remaining variables at once. The root degree bounds descend by
triangular cancellation. The differential equations descend by the
product rule in a formal power series domain.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Disc
variable {F : Type} [Field F] {l r t : ℝ} {n : ℕ}

private theorem cancel_along {A : Type} [CommRing A] [IsDomain A] (v d : A →+ A)
    (hv : ∀ x y, v (x*y) = x*v y + y*v x) (hd : ∀ x y, d (x*y) = x*d y + y*d x)
    (z : A) (a b c : ℕ → A)
    (hc : ∀ k, c k = ∑ ij ∈ Finset.antidiagonal k, a ij.1 * b ij.2)
    (ha : a 0 ≠ 0) (ha' : Along v d z a) (hc' : Along v d z c) : Along v d z b := by
  apply along_cancel (RingHom.id A) v d _ _ z a b c hc _ ha' hc'
  · intro x y
    rw [hv,mul_comm y]
    rfl
  · intro x y
    rw [hd,mul_comm y]
    rfl
  intro h
  apply ha
  have h' := congrArg (PowerSeries.coeff 0) h
  rw [translate, PowerSeries.coeff_mk, map_zero] at h'
  exact h'

theorem cancel_fibre (t : ℝ) (a b c : ℕ → MvPowerSeries (Fin n) (Fibre F t))
    (hc : ∀ k, c k = ∑ ij ∈ Finset.antidiagonal k, a ij.1 * b ij.2)
    (ha : a 0 ≠ 0)
    (ha' : ∀ j, Test t (fun k ↦ MvPowerSeries.coeff j (a k)))
    (hc' : ∀ j, Test t (fun k ↦ MvPowerSeries.coeff j (c k))) :
    ∀ j, Test t (fun k ↦ MvPowerSeries.coeff j (b k)) := by
  let := ordinary_domain (Residue F) (le_refl t)
  rw [mv_test] at ha' hc' ⊢
  have hv (i : ℕ) := mvOp_rule n _ (rootOp_rule (F := F) t i)
  refine ⟨low_cancel_series hv a b c hc ha ha'.1 hc'.1,fun i hi ↦ ?_⟩
  exact cancel_along _ _ (hv i) (mvOp_rule n _ (δ_rule i hi)) _ a b c hc ha
    (ha'.2 i hi) (hc'.2 i hi)

theorem embed_test (hl : l ≤ t) (hr : t ≤ r) (x : Outer F l r n)
    (hx : x ∈ (embedVars F l r n).range) (j : Fin n →₀ ℕ) :
    Test t (fun k ↦ MvPowerSeries.coeff j (atDisc hl hr x k)) :=
  (range_iff x).mp hx j t hl hr

theorem saturated_vars (x : WithVars F l r n) (hx : zeroVars F l r n x ≠ 0)
    (y : Outer F l r n) (h : embedVars F l r n x * y ∈ (embedVars F l r n).range) :
    y ∈ (embedVars F l r n).range := by
  apply (range_iff y).mpr
  intro j t hl hr
  have h₁ : embedVars F l r n x ∈ (embedVars F l r n).range := ⟨x,rfl⟩
  exact cancel_fibre t _ _ _ (atDisc_mul hl hr (embedVars F l r n x) y)
    (atDisc_ne_zero hl hr x hx) (embed_test hl hr _ h₁) (embed_test hl hr _ h) j

theorem dvd_vars_iff (x : WithVars F l r n) (hx : zeroVars F l r n x ≠ 0)
    (y : WithVars F l r n) :
    x ∣ y ↔ embedVars F l r n x ∣ embedVars F l r n y := by
  refine ⟨map_dvd _,?_⟩
  rintro ⟨z,hz⟩
  obtain ⟨w,rfl⟩ := saturated_vars x hx z ⟨y,hz⟩
  exact ⟨w,embed_injective (by rw [map_mul,hz])⟩

theorem contract_vars (x : WithVars F l r n) (hx : zeroVars F l r n x ≠ 0) :
    Ideal.comap (embedVars F l r n) (Ideal.span {embedVars F l r n x}) = Ideal.span {x} := by
  ext y
  rw [Ideal.mem_comap,Ideal.mem_span_singleton,Ideal.mem_span_singleton,dvd_vars_iff x hx]

theorem quotient_injective (x : WithVars F l r n) (hx : zeroVars F l r n x ≠ 0) :
    Function.Injective (Ideal.quotientMap (Ideal.span {embedVars F l r n x})
      (embedVars F l r n) (contract_vars x hx).ge) :=
  Ideal.quotientMap_injective' (contract_vars x hx).le

end ScottishThirty.Deformation.Range
end
