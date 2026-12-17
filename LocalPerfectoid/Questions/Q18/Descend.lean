module

public import LocalPerfectoid.Questions.Q18.Detect
public import LocalPerfectoid.Questions.Q18.Patching
public import LocalPerfectoid.Questions.Q09.EtaleCut

/-! # Descent of finite étale algebras over a patching square -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch

open TensorProduct
open TauCeti (ExactSquare UniversalPatching PatchingData)

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A C] [Algebra A D] [Algebra B D] [Algebra C D]
    [IsScalarTower A B D] [IsScalarTower A C D]
    {R X Y Z : Type} [CommRing R] [CommRing X] [CommRing Y] [CommRing Z]
    [Algebra A R] [Algebra A X] [Algebra A Y] [Algebra B X] [Algebra C Y] [Algebra D Z]
    [IsScalarTower A B X] [IsScalarTower A C Y]

def extension (B : Type) [CommRing B] [Algebra A B] [Algebra B X] [IsScalarTower A B X]
    (l : R →ₐ[A] X) : B ⊗[A] R →ₐ[B] X :=
  Algebra.TensorProduct.lift (Algebra.ofId B X) l (fun _ _ ↦ Commute.all _ _)

@[simp]
theorem extension_tmul (l : R →ₐ[A] X) (b : B) (x : R) :
    extension B l (b ⊗ₜ[A] x) = b • l x := by
  rw [extension, Algebra.TensorProduct.lift_tmul, Algebra.smul_def]
  rfl

theorem projective (B X : Type) [CommRing B] [CommRing X] [Algebra B X]
    [Module.Finite B X] [Algebra.Etale B X] : Module.Projective B X := by
  have : Module.FinitePresentation B X :=
    Module.FinitePresentation.of_finite_of_finitePresentation B X
  exact Module.Flat.projective_of_finitePresentation

/-- Glue finite étale algebras over a patching square. Given a ring of sections
over the union with the sheaf equalizer property, both comparison maps on this
ring are bijective. This also proves that the glued algebra is finite étale. -/
theorem descend (H : ExactSquare A B C D) (hp : UniversalPatching A B C D)
    (hm : ExactSquare.CoversMaximal A B C)
    [Module.Finite B X] [Module.Finite C Y] [Algebra.Etale B X] [Algebra.Etale C Y]
    (l : R →ₐ[A] X) (r : R →ₐ[A] Y)
    (e : D ⊗[B] X ≃ₐ[D] Z) (f : D ⊗[C] Y ≃ₐ[D] Z)
    (hcomm : ∀ t, e (1 ⊗ₜ[B] l t) = f (1 ⊗ₜ[C] r t))
    (hsep : ∀ s t, l s = l t → r s = r t → s = t)
    (hglue : ∀ x y, e (1 ⊗ₜ[B] x) = f (1 ⊗ₜ[C] y) → ∃ t, l t = x ∧ r t = y) :
    Module.Finite A R ∧ Algebra.Etale A R ∧
    Function.Bijective (extension B l) ∧ Function.Bijective (extension C r) := by
  let P : PatchingData A B C D := ⟨X, Y, e.toLinearEquiv.trans f.toLinearEquiv.symm⟩
  have : Module.Finite B P.left := inferInstanceAs (Module.Finite B X)
  have : Module.Finite C P.right := inferInstanceAs (Module.Finite C Y)
  have : Module.Projective B P.left := projective B X
  have : Module.Projective C P.right := projective C Y
  have hmem (x : X) (y : Y) :
      (x, y) ∈ P.sections ↔ e (1 ⊗ₜ[B] x) = f (1 ⊗ₜ[C] y) := by
    rw [P.mem_sections_iff]
    exact f.symm_apply_eq
  let u : R →ₗ[A] P.sections :=
    (l.toLinearMap.prod r.toLinearMap).codRestrict P.sections
      (fun t ↦ (hmem _ _).mpr (hcomm t))
  have hu : Function.Bijective u := by
    constructor
    · intro s t h
      have h' : (l s, r s) = (l t, r t) := congrArg Subtype.val h
      exact hsep _ _ (congrArg Prod.fst h') (congrArg Prod.snd h')
    · rintro ⟨⟨x, y⟩, h⟩
      obtain ⟨t, ht, ht'⟩ := hglue x y ((hmem _ _).mp h)
      exact ⟨t, Subtype.ext (Prod.ext ht ht')⟩
  let v := LinearEquiv.ofBijective u hu
  have : Module.Finite A P.sections := H.finite_sections hp
  have : Module.Projective A P.sections := H.projective_sections hp hm P
  have : Module.Finite A R := Module.Finite.equiv v.symm
  have : Module.Projective A R := Module.Projective.of_equiv v.symm
  have hb : Function.Bijective (extension B l) := by
    let w := LinearEquiv.baseChange A B _ _ v
    have h : ⇑(extension B l) = P.compareLeft ∘ w := by
      funext z
      induction z using TensorProduct.inductionOn with
      | tmul b x =>
        rw [extension_tmul, Function.comp_apply, LinearEquiv.baseChange_tmul,
        P.compareLeft_tmul]; rfl
      | add s t hs ht => simp only [map_add, hs, ht, Function.comp_apply]
    rw [h]
    exact (H.bijective_compareLeft hp).comp w.bijective
  have hc : Function.Bijective (extension C r) := by
    let w := LinearEquiv.baseChange A C _ _ v
    have h : ⇑(extension C r) = P.compareRight ∘ w := by
      funext z
      induction z using TensorProduct.inductionOn with
      | tmul c x =>
        rw [extension_tmul, Function.comp_apply, LinearEquiv.baseChange_tmul,
        P.compareRight_tmul]; rfl
      | add s t hs ht => simp only [map_add, hs, ht, Function.comp_apply]
    rw [h]
    exact (H.bijective_compareRight hp).comp w.bijective
  have : Algebra.Etale B (B ⊗[A] R) := Algebra.Etale.of_equiv (AlgEquiv.ofBijective _ hb).symm
  have : Algebra.Etale C (C ⊗[A] R) := Algebra.Etale.of_equiv (AlgEquiv.ofBijective _ hc).symm
  exact ⟨inferInstance, etale A R H, hb, hc⟩

end ScottishEighteen.Patch
end
