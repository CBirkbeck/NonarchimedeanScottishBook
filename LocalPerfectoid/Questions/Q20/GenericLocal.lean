module
public import LocalPerfectoid.Questions.Q20.GenericBasis
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Localization.BaseChange

/-! # A basis on a principal open -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function Set Submodule TensorProduct

variable {R C ι : Type} [CommRing R] [AddCommGroup C] [Module R C]
    {d : R} {A : Type} [CommRing A] [Algebra R A] [IsLocalization.Away d A]

private theorem local_free [Fintype ι] (b : ι → C)
    (he : ∀ f : ι → R, ∑ i, f i • b i = 0 → ∀ i, d * f i = 0) :
    LinearIndependent A (fun i ↦ (1 : A) ⊗ₜ[R] b i) := by
  let j := TensorProduct.mk R A C 1
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  choose! a g hg using IsLocalization.exist_integer_multiples (Submonoid.powers d) Finset.univ f
  have hgi (k : ι) : algebraMap R A (g k) = a.val • f k := hg k (Finset.mem_univ k)
  have h : j (∑ k, g k • b k) = j 0 := by
    rw [map_zero]
    have hz := congrArg (fun x : A ⊗[R] C ↦ a.val • x) hf
    simpa only [map_sum, map_smul, ← IsScalarTower.algebraMap_smul A (g _), hgi,
      j, TensorProduct.mk_apply, smul_assoc, Finset.smul_sum, smul_zero] using hz
  obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers d) h
  rw [smul_zero] at hs
  simp only [Submonoid.smul_def, Finset.smul_sum, smul_smul] at hs
  have h0 := congrArg (algebraMap R A) (he (fun k ↦ s.val * g k) hs i)
  rw [map_mul, map_mul, map_zero, hgi, Algebra.smul_def] at h0
  simpa only [(IsLocalization.Away.algebraMap_isUnit d (S := A)).mul_right_eq_zero,
    (IsLocalization.map_units A s).mul_right_eq_zero,
    (IsLocalization.map_units A a).mul_right_eq_zero] using h0

private theorem local_span (b : ι → C)
    (hs : ∀ x : C, ∃ m : ℕ, d ^ m • x ∈ span R (range b)) :
    ⊤ ≤ span A (range fun i ↦ (1 : A) ⊗ₜ[R] b i) := by
  let j := TensorProduct.mk R A C 1
  let L := span A (range (j ∘ b))
  have hm (x : C) : j x ∈ L := by
    obtain ⟨m, hx⟩ := hs x
    have he : j (d ^ m • x) ∈ L := by
      apply span_subset_span R A
      rw [Set.range_comp, ← LinearMap.map_span]
      exact Submodule.mem_map_of_mem hx
    rw [map_smul, ← IsScalarTower.algebraMap_smul A, map_pow] at he
    let u := ((IsLocalization.Away.algebraMap_isUnit d (S := A)).pow m).unit
    have hi := L.smul_mem (↑(u⁻¹) : A) he
    rwa [← mul_smul, show ↑(u⁻¹) * (algebraMap R A d) ^ m = (1 : A) from u.inv_val, one_smul] at hi
  intro x h
  clear h
  change x ∈ L
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact L.add_mem hx hy
  | tmul a y =>
    have hh := L.smul_mem a (hm y)
    simpa only [j, TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one] using hh

theorem generic_local [Nontrivial R] [Finite ι] (b : ι → C) (hb : span R (range b) = ⊤) :
    ∃ d : R, d ≠ 0 ∧ ∃ (n : ℕ) (u : Fin n → ι)
      (e : Module.Basis (Fin n) (Localization.Away d) ((Localization.Away d) ⊗[R] C)),
      ∀ i, e i = 1 ⊗ₜ[R] b (u i) := by
  obtain ⟨d, hd, n, u, hs, he⟩ := generic_basis_of_span b hb
  refine ⟨d, hd, n, u, Module.Basis.mk (local_free (b ∘ u) he) (local_span (b ∘ u) hs), ?_⟩
  intro i
  exact Module.Basis.mk_apply _ _ i

end ScottishTwenty.Ordinary
end
