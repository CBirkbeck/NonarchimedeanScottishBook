module
public import LocalPerfectoid.Questions.Q20.GenericDiscr

/-! # A finite étale open with a basis from a prescribed list -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function Set TensorProduct

variable {R C ι : Type} [CommRing R] [CommRing C] [Algebra R C]

private theorem shrink {d : R} (δ : Localization.Away d) (hδ : δ ≠ 0) :
    ∃ f : R, f ≠ 0 ∧ ∃ (_ : Algebra (Localization.Away d) (Localization.Away f)),
      IsScalarTower R (Localization.Away d) (Localization.Away f) ∧
        IsUnit (algebraMap (Localization.Away d) (Localization.Away f) δ) := by
  let A := Localization.Away d
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers d) δ
  change δ * algebraMap R A s.val = algebraMap R A a at hs
  have ha : a * d ≠ 0 := by
    intro h
    have hz := congrArg (algebraMap R A) h
    rw [map_mul, map_zero, ← hs] at hz
    exact hδ ((IsLocalization.map_units A s).mul_left_eq_zero.mp
      ((IsLocalization.Away.algebraMap_isUnit d (S := A)).mul_left_eq_zero.mp hz))
  let D := Localization.Away (a * d)
  have hu : IsUnit (algebraMap R D (a * d)) := IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hu
  have hd := isUnit_of_mul_isUnit_right hu
  let : Algebra A D := (IsLocalization.Away.lift (S := A) d hd).toAlgebra
  have ht : IsScalarTower R A D := IsScalarTower.of_algebraMap_eq
    fun x ↦ (IsLocalization.Away.lift_eq d hd x).symm
  refine ⟨a * d, ha, ‹Algebra A D›, ht, ?_⟩
  have hm := isUnit_of_mul_isUnit_left hu
  rw [IsScalarTower.algebraMap_apply R A D, ← hs, map_mul] at hm
  exact isUnit_of_mul_isUnit_left hm

private theorem base_change {A D : Type} [CommRing A] [CommRing D] [Algebra R A]
    [Algebra R D] [Algebra A D] [IsScalarTower R A D] {n : ℕ}
    (e : Module.Basis (Fin n) A (A ⊗[R] C)) (v : Fin n → C)
    (he : ∀ i, e i = 1 ⊗ₜ[R] v i)
    (hu : IsUnit (algebraMap A D (Algebra.discr A e))) :
    ∃ w : Module.Basis (Fin n) D (D ⊗[R] C),
      (∀ i, w i = 1 ⊗ₜ[R] v i) ∧ IsUnit (Algebra.discr D w) := by
  let c := Algebra.TensorProduct.cancelBaseChange R A D D C
  let w := (Algebra.TensorProduct.basis D e).map c.toLinearEquiv
  refine ⟨w, fun i ↦ ?_, (TauCeti.Algebra.etale_iff_isUnit_discr w).mp ?_⟩
  · rw [show w = _ from rfl, Module.Basis.map_apply, Algebra.TensorProduct.basis_apply, he]
    change c ((1 : D) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] v i)) = _
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  · have : Algebra.Etale D (D ⊗[A] (A ⊗[R] C)) :=
      (TauCeti.Algebra.isUnit_algebraMap_discr_iff_etale_baseChange e D).mp hu
    exact Algebra.Etale.of_equiv c

/-- Over a reduced base with perfect residue fields, any reduced finite algebra
is finite étale on a nonempty principal open. Any fixed generating family contains
a subfamily giving a basis there. -/
theorem generic_etale [IsReduced R] [Nontrivial R] [IsReduced C] [Finite ι]
    (hperf : ∀ (p : Ideal R) [p.IsPrime], PerfectField p.ResidueField)
    (b : ι → C) (hb : Submodule.span R (range b) = ⊤) :
    ∃ d : R, d ≠ 0 ∧ ∃ (n : ℕ) (u : Fin n → ι)
      (e : Module.Basis (Fin n) (Localization.Away d) ((Localization.Away d) ⊗[R] C)),
      (∀ i, e i = 1 ⊗ₜ[R] b (u i)) ∧ IsUnit (Algebra.discr (Localization.Away d) e) := by
  obtain ⟨d, hd, n, u, e, he⟩ := generic_local b hb
  obtain ⟨f, hf, _, _, hu⟩ := shrink _ (discriminant_ne_zero hperf hd e)
  exact ⟨f, hf, n, u, base_change e (b ∘ u) he hu⟩

end ScottishTwenty.Ordinary
end
