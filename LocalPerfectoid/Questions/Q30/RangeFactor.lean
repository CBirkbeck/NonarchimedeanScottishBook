module

public import LocalPerfectoid.Questions.Q30.RangeSaturated
public import LocalPerfectoid.Questions.Q30.QuadraticFactor
public import LocalPerfectoid.Questions.Q30.Divisor

/-!
# Clearing denominators in the ordinary ambient algebra

One can work directly with the ordinary remainder, including in the
double-factor test. A square denominator preserves coefficient
derivations in characteristic two. The fourth power clears ordinary
division by the resulting polynomial uniformly in bounded degrees.
-/

@[expose] public section
namespace ScottishThirty.QuadraticFactor
open Polynomial
variable {K E : Type*} [Field K] [Field E]

theorem horizontal_of_combined (ι : K →+* E) (v d : Derivation ℤ E E)
    {Q f : K[X]} (hm : Q.Monic) (hi : Irreducible Q) (hd : Q ∣ f) (hn : ¬ Q ^ 2 ∣ f)
    (hv : ∀ i, v (ι (Q.coeff i)) = 0) {u : E[X]} (hu : IsCoprime (Q.map ι) u)
    (he : Q.map ι ∣ onCoeffs v (f.map ι) + u * onCoeffs d (f.map ι)) :
    ∀ i, d (ι (Q.coeff i)) = 0 := by
  have hx := (simple_dvd_iff ι v hm hi hd hn).mpr hv
  apply (simple_dvd_iff ι d hm hi hd hn).mp
  exact hu.dvd_of_dvd_mul_left ((dvd_add_right hx).mp he)

theorem square_denominator (R : Type*) [CommRing R] [IsDomain R]
    [Algebra R K] [IsFractionRing R K] {W : K[X]} (hw : W.Monic) (d : ℕ) :
    ∃ (c : R) (a : R[X]), c ≠ 0 ∧
      a.map (algebraMap R K) = C (algebraMap R K (c ^ 2)) * W ∧
      ∀ f : R[X], f.natDegree < d → W ∣ f.map (algebraMap R K) → a ∣ C (c ^ 4) * f := by
  let ι := algebraMap R K
  obtain ⟨c,hc,⟨q,hq⟩,hd⟩ := division_denominator R W d
  change q.map ι = C (ι c) * W at hq
  refine ⟨c,C c * q,hc,?_,?_⟩
  · change _ = C (ι _) * _
    rw [Polynomial.map_mul,map_C,hq,_root_.map_pow,_root_.map_pow,sq,mul_assoc]
  intro f hf h
  obtain ⟨y,hy⟩ := hd f hf
  change y.map ι = C (ι c) * (f.map ι /ₘ W) at hy
  obtain ⟨z,hz⟩ := h
  change f.map ι = W * z at hz
  rw [hz,mul_divByMonic_cancel_left _ hw] at hy
  refine ⟨C c * y,?_⟩
  apply Polynomial.map_injective ι (IsFractionRing.injective R K)
  simp only [Polynomial.map_mul,map_C,hq,hy,hz,Polynomial.map_pow,_root_.map_pow]
  ring

end ScottishThirty.QuadraticFactor

namespace ScottishThirty.Deformation.Range

theorem fg_of_ambient {F : Type} [Field F] {l r : ℝ} (h : l ≤ r) {n : ℕ}
    {I : Ideal (WithVars F l r n)} {c a : WithVars F l r n}
    (hc : c ≠ 0) (hnoeth : IsNoetherianRing (WithVars F l r n ⧸ Ideal.span {c}))
    (ha : a ∈ I) (h₀ : zeroVars F l r n a ≠ 0)
    (hd : ∀ x ∈ I, embedVars F l r n a ∣ embedVars F l r n c * embedVars F l r n x) :
    I.FG := by
  let := domain F h
  apply fg_of_denominator (fun _ _ he ↦ mul_left_cancel₀ hc he) hnoeth ha
  intro x hx
  rw [dvd_vars_iff a h₀,map_mul]
  exact hd x hx

end ScottishThirty.Deformation.Range
