module
public import LocalPerfectoid.Questions.Q25.FiniteSquare
import TauCeti.RingTheory.Huber.Pair.Finite.MonicRelation

/-! # From algebraic finite base change to pushouts of Huber pairs -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Descent
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology TensorProduct

section
variable {A B U V : Type}
    [CommRing A] [CommRing B] [CommRing U] [CommRing V]
    [Algebra A B] [Algebra A U] [Algebra A V] [Algebra B V] [IsScalarTower A B V]
    (m : U →ₐ[A] V) (h : Function.Bijective (m.toLinearMap.liftBaseChange B))

include h in
theorem lift_tensor {X : Type} [CommRing X]
    (χ : B →+* X) (ψ : U →+* X)
    (he : χ.comp (algebraMap A B) = ψ.comp (algebraMap A U)) :
    ∃! w : V →+* X, w.comp (algebraMap B V) = χ ∧ w.comp m.toRingHom = ψ := by
  let : Algebra B X := χ.toAlgebra
  let : Algebra A X := (χ.comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B X := IsScalarTower.of_algebraMap_eq' rfl
  let s : U →ₐ[A] X := { ψ with commutes' := fun a ↦ RingHom.congr_fun he.symm a }
  let t : B ⊗[A] U →ₐ[B] V :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) m (fun _ _ ↦ Commute.all _ _)
  let t' : B ⊗[A] U →ₐ[B] X :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) s (fun _ _ ↦ Commute.all _ _)
  have ht (b : B) (u : U) : t (b ⊗ₜ[A] u) = algebraMap B V b * m u := by
    exact Algebra.TensorProduct.lift_tmul _ _ _ b u
  have ht' (b : B) (u : U) : t' (b ⊗ₜ[A] u) = χ b * ψ u := by
    exact Algebra.TensorProduct.lift_tmul _ _ _ b u
  have he' : m.toLinearMap.liftBaseChange B = t.toLinearMap := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul b u =>
      rw [LinearMap.liftBaseChange_tmul, Algebra.smul_def]
      exact (ht b u).symm
  rw [he'] at h
  let e := AlgEquiv.ofBijective t h
  let w := t'.comp e.symm.toAlgHom
  have hw (z : B ⊗[A] U) : w (t z) = t' z := congrArg t' (e.symm_apply_apply z)
  refine ⟨w.toRingHom, ⟨w.comp_algebraMap, ?_⟩, ?_⟩
  · ext u
    have hu := hw (1 ⊗ₜ[A] u)
    rw [ht, ht', map_one, one_mul, map_one, one_mul] at hu
    exact hu
  · rintro v ⟨hv, hv'⟩
    ext x
    obtain ⟨z, rfl⟩ := e.surjective x
    change v (t z) = w (t z)
    rw [hw]
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul b u =>
      rw [ht, ht', map_mul]
      exact congrArg₂ (· * ·) (RingHom.congr_fun hv b) (RingHom.congr_fun hv' u)

end

variable {A B U V : Type}
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] [CompleteSpace B] [T2Space B]
    [CommRing U] [UniformSpace U] [IsUniformAddGroup U] [IsTopologicalRing U]
    [IsTateRing U] [CompleteSpace U] [T2Space U]
    [CommRing V] [UniformSpace V] [IsUniformAddGroup V] [IsTopologicalRing V]
    [IsTateRing V] [CompleteSpace V] [T2Space V]
    {S : Pair A} {T : Pair B} {R : Pair U} {W : Pair V}

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]
  [IsUniformAddGroup U] [CompleteSpace U] [T2Space U] in
theorem Push.of_base_change [Algebra A U] [Algebra A B]
    [Algebra A V] [Algebra B V] [IsScalarTower A B V]
    {l : S.Hom T} {f : S.Hom R} {g : T.Hom W} {r : R.Hom W}
    (hl : l.toRingHom = algebraMap A B) (hf : f.toRingHom = algebraMap A U)
    (hg : g.toRingHom = algebraMap B V) (m : U →ₐ[A] V) (hm : m.toRingHom = r.toRingHom)
    (hg' : g.IsFinite) (h : Function.Bijective (m.toLinearMap.liftBaseChange B)) :
    Push l f g r := by
  intro X _ _ _ _ _ _ _ P _ χ ψ he
  have he' := congrArg Pair.Hom.toRingHom he
  rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp, hl, hf] at he'
  obtain ⟨v, ⟨hv, hv'⟩, huniq⟩ := lift_tensor m h χ.toRingHom ψ.toRingHom he'
  have : Module.Finite B V := RingHom.finite_algebraMap.mp (hg ▸ hg'.finite)
  obtain ⟨w, hw⟩ := finite_lift hg' hg χ v (by rw [hg, hv])
  refine ⟨w, ⟨Pair.Hom.ext ?_, Pair.Hom.ext ?_⟩, ?_⟩
  · rw [Pair.Hom.toRingHom_comp, hw, hg, hv]
  · rw [Pair.Hom.toRingHom_comp, hw, ← hm, hv']
  · rintro z ⟨hz, hz'⟩
    apply Pair.Hom.ext
    rw [hw]
    apply huniq
    rw [← hg, hm, ← Pair.Hom.toRingHom_comp, ← Pair.Hom.toRingHom_comp, hz, hz']
    exact ⟨rfl, rfl⟩

end ScottishTwentyFive.Eventual.Descent
end
