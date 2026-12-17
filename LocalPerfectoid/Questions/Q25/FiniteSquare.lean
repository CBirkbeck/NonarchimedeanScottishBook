module
public import LocalPerfectoid.Questions.Q25.FiniteModel
import TauCeti.RingTheory.Huber.OpenMapping
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Finite affinoid squares and algebraic base change -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Descent
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology TensorProduct

section

variable {A U X : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing U] [UniformSpace U] [IsUniformAddGroup U] [IsTopologicalRing U]
    [IsTateRing U] [CompleteSpace U] [T2Space U]
    [CommRing X] [TopologicalSpace X] [IsTopologicalRing X] [IsHuberRing X]
    {S : Pair A} {T : Pair U} {P : Pair X}

omit [T2Space A] in
theorem finite_lift [Algebra A U] [Module.Finite A U] {φ : S.Hom T}
    (hf : φ.IsFinite) (he : φ.toRingHom = algebraMap A U)
    (χ : S.Hom P) (g : U →+* X) (hg : g.comp φ.toRingHom = χ.toRingHom) :
    ∃ w : T.Hom P, w.toRingHom = g := by
  have : (uniformity U).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  have : TopologicalSpace.IsCompletelyMetrizableSpace U := by infer_instance
  have : ContinuousSMul A U :=
    continuousSMul_of_algebraMap _ _ (he ▸ φ.continuous_toRingHom)
  have : IsModuleTopology A U := IsTateRing.isModuleTopology
  have hc : Continuous g := by
    apply IsModuleTopology.continuous_of_ringHom (R := A)
    rw [← he]
    exact χ.continuous_toRingHom.congr fun a ↦ RingHom.congr_fun hg.symm a
  have hp : T.plus ≤ P.plus.comap g := by
    have := P.isRingOfIntegralElements.isIntegrallyClosedIn
    rw [hf.plus_eq]
    refine Subring.integralClosure_subring_le_iff.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    change g (φ.toRingHom a) ∈ P.plus
    rw [← RingHom.comp_apply, hg]
    exact χ.map_mem_plus a ha
  exact ⟨⟨g, hc, fun _ h ↦ hp h⟩, rfl⟩

end

section
variable {A B U V : Type}
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    [CommRing U] [UniformSpace U] [IsUniformAddGroup U]
    [IsTopologicalRing U] [IsTateRing U] [CompleteSpace U] [T2Space U]
    [CommRing V] [UniformSpace V] [IsUniformAddGroup V]
    [IsTopologicalRing V] [IsTateRing V] [CompleteSpace V] [T2Space V]
    {S : Pair A} {T : Pair B} {R : Pair U} {W : Pair V}

/-- The pushout property tested on complete sheafy Tate pairs. -/
def Push (l : S.Hom T) (f : S.Hom R) (g : T.Hom W) (r : R.Hom W) : Prop :=
  ∀ (X : Type) [CommRing X] [UniformSpace X] [IsUniformAddGroup X] [IsTopologicalRing X]
    [IsTateRing X] [CompleteSpace X] [T2Space X] (P : Pair X),
      IsSheafyForEveryPresentation P.plus →
        ∀ (χ : T.Hom P) (ψ : R.Hom P), χ.comp l = ψ.comp f →
          ∃! w : W.Hom P, w.comp g = χ ∧ w.comp r = ψ

omit [T2Space A] in
/-- A geometric pullback along a finite affinoid map is represented
by the ordinary tensor product with its natural topology. -/
theorem Push.base_change [IsStronglyNoetherian B]
    [Algebra A U] [Module.Finite A U] [Algebra A B]
    [Algebra A V] [Algebra B V] [IsScalarTower A B V]
    {l : S.Hom T} {f : S.Hom R} {g : T.Hom W} {r : R.Hom W}
    (hw : IsSheafyForEveryPresentation W.plus)
    (hl : l.toRingHom = algebraMap A B) (hf : f.toRingHom = algebraMap A U)
    (hg : g.toRingHom = algebraMap B V) (m : U →ₐ[A] V) (hm : m.toRingHom = r.toRingHom)
    (hf' : f.IsFinite) (h : Push l f g r) :
    Function.Bijective (m.toLinearMap.liftBaseChange B) ∧ g.IsFinite := by
  let D := B ⊗[A] U
  have : Module.Finite B D := by unfold D; infer_instance
  obtain ⟨_, _, _, _, _, _, _, _, P, hP, χ, hχ, hχ'⟩ := finite_model T D
  let i : U →ₐ[A] D := Algebra.TensorProduct.includeRight
  have hi : i.toRingHom.comp f.toRingHom = (χ.comp l).toRingHom := by
    rw [Pair.Hom.toRingHom_comp, hl, hf, hχ]
    ext a
    exact (i.commutes a).trans (IsScalarTower.algebraMap_apply A B D a)
  obtain ⟨ψ, hψ⟩ := finite_lift hf' hf (χ.comp l) i.toRingHom hi
  have hc : χ.comp l = ψ.comp f := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp ψ, hψ, hi]
  obtain ⟨w, ⟨hw₁, hw₂⟩, -⟩ := h D P hP χ ψ hc
  let t : D →ₐ[B] V :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) m (fun _ _ ↦ Commute.all _ _)
  have ht : t.toRingHom.comp χ.toRingHom = g.toRingHom := by
    rw [hg, hχ]
    exact t.comp_algebraMap
  obtain ⟨s, hs⟩ := finite_lift hχ' hχ g t.toRingHom ht
  have he (x : U) : t (i x) = m x := by
    change (Algebra.ofId B V) 1 * m x = _
    rw [map_one, one_mul]
  have hsg : s.comp χ = g := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, hs, ht]
  have hsr : s.comp ψ = r := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, hs, hψ, ← hm]
    exact RingHom.ext he
  have ha : g.comp l = r.comp f := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp, hg, hl, hf, ← hm]
    ext a
    exact (IsScalarTower.algebraMap_apply A B V a).symm.trans (m.commutes a).symm
  have hsw : s.comp w = Pair.Hom.id _ := by
    refine (h V W hw g r ha).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rw [Pair.Hom.comp_assoc, hw₁, hsg]
    · rw [Pair.Hom.comp_assoc, hw₂, hsr]
    · exact Pair.Hom.ext (by rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_id, RingHom.id_comp])
    · exact Pair.Hom.ext (by rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_id, RingHom.id_comp])
  have h₁ : Function.RightInverse w.toRingHom t := by
    intro x
    have hh := congrArg Pair.Hom.toRingHom hsw
    rw [Pair.Hom.toRingHom_comp, hs, Pair.Hom.toRingHom_id] at hh
    exact RingHom.congr_fun hh x
  have hv (u : U) : w.toRingHom (m u) = i u := by
    have hh := congrArg Pair.Hom.toRingHom hw₂
    rw [Pair.Hom.toRingHom_comp, ← hm, hψ] at hh
    exact RingHom.congr_fun hh u
  have hb (b : B) : w.toRingHom (algebraMap B V b) = algebraMap B D b := by
    have hh := congrArg Pair.Hom.toRingHom hw₁
    rw [Pair.Hom.toRingHom_comp, hg, hχ] at hh
    exact RingHom.congr_fun hh b
  have h₂ : Function.LeftInverse w.toRingHom t := by
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul b u =>
      have hu : b ⊗ₜ[A] u = algebraMap B D b * i u := by
        change _ = (b ⊗ₜ[A] (1 : U)) * ((1 : B) ⊗ₜ[A] u)
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hu, map_mul, map_mul, t.commutes, hb, he, hv]
  have he' : m.toLinearMap.liftBaseChange B = t.toLinearMap := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul b u =>
      rw [LinearMap.liftBaseChange_tmul, Algebra.smul_def]
      exact (Algebra.TensorProduct.lift_tmul (Algebra.ofId B V) m
        (fun _ _ ↦ Commute.all _ _) b u).symm
  have hbij : Function.Bijective t := ⟨h₂.injective, h₁.surjective⟩
  refine ⟨by rw [he']; exact hbij, Pair.Hom.isFinite_of_finite_of_isIntegral_plus ?_ ?_⟩
  · rw [hg]
    exact RingHom.finite_algebraMap.mpr (Module.Finite.of_surjective t.toLinearMap hbij.surjective)
  · intro v hv'
    have hi : P.plus ≤
      (integralClosure (T.plus.map g.toRingHom) V).toSubring.comap s.toRingHom := by
      rw [hχ'.plus_eq]
      apply Subring.integralClosure_subring_le_iff.mpr
      rintro _ ⟨b, hbb, rfl⟩
      change s.toRingHom (χ.toRingHom b) ∈ integralClosure (T.plus.map g.toRingHom) V
      rw [← RingHom.comp_apply, hs, ht]
      exact algebraMap_mem (integralClosure (T.plus.map g.toRingHom) V)
        ⟨g.toRingHom b, b, hbb, rfl⟩
    have hj := hi (w.map_mem_plus _ hv')
    rw [Subring.mem_comap, hs] at hj
    exact (h₁ v ▸ hj)

end
end ScottishTwentyFive.Eventual.Descent
end
