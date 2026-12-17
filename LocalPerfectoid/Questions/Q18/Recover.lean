module

public import LocalPerfectoid.Questions.Q18.PairChange

/-! # Completed pushouts over finite étale algebras -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch

open TauCeti.Huber TauCeti.ValuationSpectrum TensorProduct

variable {A B C D : Type}
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsHuberRing D]
  {S : Pair A} {T : Pair B} {U : Pair C} {W : Pair D}
  {r : S.Hom T} {g : S.Hom U} {i : T.Hom W} {s : U.Hom W}

/-- A completed pushout of an open representing restriction represents the
preimage open. -/
theorem Represents.preimage {V : Set (spa S.plus)} (hr : Represents r V)
    (H : IsCompletedPushout r g i s) : Represents s (g.spaComap ⁻¹' V) := by
  constructor
  · intro y
    change (g.spaComap ∘ s.spaComap) y ∈ V
    rw [← Pair.Hom.spaComap_comp, ← H.condition, Pair.Hom.spaComap_comp]
    exact hr.image _
  · intro L _ _ _ _ _ _ _ Z b hb
    obtain ⟨a, ha, ha'⟩ := hr.lift L Z (b.comp g) (by
      rw [Pair.Hom.spaComap_comp]
      exact hb)
    obtain ⟨k, ⟨h₁, h₂⟩, hk⟩ := H.existsUnique_desc _ Z a b ha
    refine ⟨k, h₂, fun k' h ↦ hk k' ⟨ha' _ ?_, h⟩⟩
    change k'.comp s = b at h
    rw [Pair.Hom.comp_assoc, H.condition, ← Pair.Hom.comp_assoc, h]

/-- Over a finite étale algebra, the algebraic tensor universal property
already gives completed base change with the original integral subrings. -/
theorem recover [Algebra A B] [Algebra A C] [Algebra B D]
    (hr : r.toRingHom = algebraMap A B) (hg : g.toRingHom = algebraMap A C)
    (hi : i.toRingHom = algebraMap B D) (het : i.IsFiniteEtale)
    (hc : i.comp r = s.comp g) (e : B ⊗[A] C ≃ₐ[B] D)
    (he : ∀ x, e (1 ⊗ₜ[A] x) = s.toRingHom x) : IsCompletedPushout r g i s := by
  refine IsCompletedPushout.of_existsUnique_desc hc ?_
  intro L _ _ _ _ _ _ _ Z a b hab
  let _ := a.toRingHom.toAlgebra
  let _ := (a.comp r).toRingHom.toAlgebra
  have ha : a.toRingHom = algebraMap B L := rfl
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq' (by
    change (a.comp r).toRingHom = a.toRingHom.comp (algebraMap A B)
    rw [Pair.Hom.toRingHom_comp, hr])
  have hβ : b.toRingHom.comp (algebraMap A C) = algebraMap A L := by
    rw [← hg, ← Pair.Hom.toRingHom_comp, ← hab]
    rfl
  let β : C →ₐ[A] L := { b.toRingHom with commutes' := fun x ↦ DFunLike.congr_fun hβ x }
  let ψ := (extension B β).comp e.symm.toAlgHom
  obtain ⟨k, hk⟩ := het.exists_hom a ψ.toRingHom (by
    rw [hi, ha]
    exact RingHom.ext ψ.commutes)
  have hk₁ : k.comp i = a := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, hk, hi, ha]
    exact RingHom.ext ψ.commutes
  have hk₂ : k.comp s = b := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, hk]
    refine RingHom.ext fun x ↦ ?_
    change extension B β (e.symm (s.toRingHom x)) = b.toRingHom x
    rw [← he, e.symm_apply_apply, extension_tmul, one_smul]
    rfl
  refine ⟨k, ⟨hk₁, hk₂⟩, fun t ht ↦ ?_⟩
  have h₁ : t.toRingHom.comp (algebraMap B D) = k.toRingHom.comp (algebraMap B D) := by
    rw [← hi, ← Pair.Hom.toRingHom_comp, ← Pair.Hom.toRingHom_comp, ht.1, hk₁]
  have h₂ : t.toRingHom.comp s.toRingHom = k.toRingHom.comp s.toRingHom := by
    rw [← Pair.Hom.toRingHom_comp, ← Pair.Hom.toRingHom_comp, ht.2, hk₂]
  apply Pair.Hom.ext
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := e.surjective x
  induction z using TensorProduct.inductionOn with
  | tmul a c =>
    have ht₁ : t.toRingHom (algebraMap B D a) = k.toRingHom (algebraMap B D a) :=
      DFunLike.congr_fun h₁ _
    have ht₂ : t.toRingHom (s.toRingHom c) = k.toRingHom (s.toRingHom c) :=
      DFunLike.congr_fun h₂ _
    have hxy : a • ((1 : B) ⊗ₜ[A] c) = a ⊗ₜ[A] c := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [← hxy, map_smul, Algebra.smul_def, he, map_mul, map_mul, ht₁, ht₂]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

end ScottishEighteen.Patch
end
