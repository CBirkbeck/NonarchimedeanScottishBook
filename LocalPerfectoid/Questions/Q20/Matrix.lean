module
public import LocalPerfectoid.Questions.Q20.Table
import LocalPerfectoid.Questions.Q20.CycloGal
import Mathlib.Tactic.Ring

/-! # The two compatible matrix coefficients and their integral bounds -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Kummer.Node
open ScottishTwenty.Fourier Polynomial Finset

universe u
variable {p : ℕ} [hp : Fact p.Prime] {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
    {cut : ℕ} {D : Data p S} {N M : Node D R cut} {Z : Roots p (PadicAlgCl p)}
    {B : Type*} [CommRing B] [Algebra S B] {n : ℕ}
    {ρ : R →+* B} {φ : PadicAlgCl p →+* B} {U : B} {α : ℚ_[p] →+* R}
    (hφ : ∀ r, φ (algebraMap ℚ_[p] (PadicAlgCl p) r) = ρ (α r))
local notation "η" => algebraMap S B

lemma Weight.product_bound {x y : B} (hx : Weight D cut n x) (hy : Weight D cut n y) :
    IsIntegral S (η (D.t cut) * (x * y)) := by
  have he : η (D.t cut) * (x * y) = η (D.t (cut + 1)) ^ (p - 2) * (η (D.t (cut + 1)) * x) *
    (η (D.t (cut + 1)) * y) := by
    have ht : η (D.t cut) = η (D.t (cut + 1)) ^ (p - 2) * η (D.t (cut + 1)) * η
      (D.t (cut + 1)) := by
      rw [← pow_succ, ← pow_succ, show p - 2 + 1 + 1 = p by have := hp.out.two_le; omega,
        ← map_pow, D.roots]
    rw [ht]
    ring
  rw [he]
  exact ((isIntegral_algebraMap.pow _).mul hx.bound).mul hy.bound

lemma Split.expandMonomial (h : Split Z (N.grow n) (n + 1) False ρ φ U) :
    ∃ (δ : Type) (_ : Fintype δ) (k : δ → ℕ) (w : δ → B),
      (∀ i, Weight D cut (n + 1) (w i)) ∧ (∑ i, w i) = 1 ∧
      ∀ y ∈ H (PadicAlgCl p) p (n + 1),
        ρ (N.monomialTable Z y) = ∑ i, w i * (φ (y ^ (k i)) * U ^ (Z.code (n + 1) y)) := by
  obtain ⟨δ, _, f, k, w, _, _, hx, hw, hs, hP⟩ := h
  refine ⟨δ, inferInstance, k, w, hw, hs, fun y hy ↦ ?_⟩
  rw [monomialTable_eq _ _ hy, projectMonomial, hP]
  apply sum_congr rfl
  intro i _
  rw [map_pow, hx, mul_pow, ← pow_mul, mul_comm (k i), pow_mul, ← map_pow, (Z.spec hy).2, map_pow]

include hφ in
lemma Split.expandScalar (h : Split Z (M.grow n) (n + 1) True ρ φ 1) :
    ∃ (δ : Type) (_ : Fintype δ) (σ : δ → PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (w : δ → B),
      (∀ i, Weight D cut (n + 1) (w i)) ∧ (∑ i, w i) = 1 ∧
      ∀ z ∈ Subfield.closure (H (PadicAlgCl p) p (n + 1) : Set _),
        ρ (M.scalarTable Z α z) = ∑ i, w i * φ (σ i z) := by
  obtain ⟨δ, _, f, k, w, hf, hk, hx, hw, hs, hP⟩ := h
  choose σ hσ using fun i ↦ gal_pow (Z.prim (n + 1)) (k i) (hk i trivial).2
  refine ⟨δ, inferInstance, σ, w, hw, hs, fun z hz ↦ ?_⟩
  obtain ⟨P, hz', he⟩ := M.scalarTable_eq Z α (n := n) (z := z) (field_repr (Z.prim (n + 1)) hz)
  rw [he, projectPolynomial, hP, ← hz', aeval_def]
  apply sum_congr rfl
  intro i _
  let τ := (σ i).toAlgHom.toRingHom
  have he : (f i).comp ((M.grow n).g.comp α) =
      φ.comp (τ.comp (algebraMap ℚ_[p] (PadicAlgCl p))) := by
    ext r
    change f i ((M.grow n).g (α r)) = φ (σ i (algebraMap ℚ_[p] (PadicAlgCl p) r))
    rw [hf, AlgEquiv.commutes, hφ]
  change _ = w i * φ (τ _)
  rw [hom_eval₂, hom_eval₂, hom_eval₂, he, hx, mul_one]
  change _ = w i * eval₂ _ (φ (σ i (Z.root _))) P
  rw [hσ, map_pow]

end ScottishTwenty.Kummer.Node
end
