module

public import LocalPerfectoid.Questions.Q18.PullChart
public import LocalPerfectoid.Questions.Q18.Descend

/-! # Base change of finite étale charts with lifting and surjectivity -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch.Chart

open TauCeti TauCeti.Huber TauCeti.AdicSpace CategoryTheory TensorProduct

theorem finite_surjective {S T : Chart} {s : Hom S T} (hs : s.IsFiniteEtale) :
    Function.Surjective (map s).base ↔ s.toRingHom.FaithfullyFlat := by
  rw [← hs.surjective_spaComap_iff]
  constructor
  · intro h x
    obtain ⟨a, rfl⟩ := S.point.surjective x
    obtain ⟨y, rfl⟩ := h a
    exact ⟨T.point y, (point_map s y).symm⟩
  · intro h x
    change x ∈ Set.range (map s).base
    rw [range_map]
    exact h (S.point x)

def RingLift {S T U W : Chart} (r : Hom S T) (g : Hom S U) (i : Hom T W)
    (j : Hom U W) : Prop :=
  ∀ (E : Type) [CommRing E] (a : T.R →+* E) (b : U.R →+* E),
    a.comp r.toRingHom = b.comp g.toRingHom → ∃ l : W.R →+* E,
      l.comp i.toRingHom = a ∧ l.comp j.toRingHom = b

/-- Base change along a finite étale pair over a stably uniform chart.
The square is a pullback in the ambient category of adic spaces. -/
theorem pull_full {S T U : Chart} [IsStablyUniform T.R] (r : Hom S T) (g : Hom S U)
    (h : g.IsFiniteEtale) :
    ∃ (W : Chart) (i : Hom T W) (j : Hom U W), i.IsFiniteEtale ∧
      RingLift r g i j ∧
      (Function.Surjective (map g).base → Function.Surjective (map i).base) ∧
      IsPullback (morphism i) (morphism j) (morphism r) (morphism g) := by
  let A := S.R
  let B := T.R
  let C := U.R
  let _ : Algebra A B := r.toRingHom.toAlgebra
  let _ : Algebra A C := g.toRingHom.toAlgebra
  have hr : r.toRingHom = algebraMap A B := rfl
  have hg : g.toRingHom = algebraMap A C := rfl
  have : Module.Finite A C := h.finite
  have : Algebra.Etale A C := h.etale
  let _ := moduleTopology B (B ⊗[A] C)
  have : IsModuleTopology B (B ⊗[A] C) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing B (B ⊗[A] C)
  let _ := IsTopologicalAddGroup.rightUniformSpace (B ⊗[A] C)
  have : IsUniformAddGroup (B ⊗[A] C) := isUniformAddGroup_of_addCommGroup
  have : IsTateRing (B ⊗[A] C) := IsTateRing.of_isModuleTopology (A := B)
  obtain ⟨_, _⟩ := ScottishNine.Laurent.complete_tensor (A := A) (D := B) C
  have : IsStablyUniform (B ⊗[A] C) :=
    ScottishNine.stablyUniform_finite_etale_complete (A := B)
  let E := T.pair.finiteAlgebra (B ⊗[A] C)
  have hE := isSheafyForEveryPresentation_of_isStablyUniform E.isRingOfIntegralElements
  let W : Chart := ⟨_, E, hE⟩
  let i : T.pair.Hom E := Pair.finiteAlgebra.algebraHom T.pair _
  have hi : i.toRingHom = algebraMap B (B ⊗[A] C) :=
    Pair.finiteAlgebra.algebraHom_toRingHom _ _
  have heta : i.IsFiniteEtale := Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _
  let ι : C →ₐ[A] B ⊗[A] C := Algebra.TensorProduct.includeRight
  obtain ⟨j, hj⟩ := h.exists_hom (i.comp r) ι.toRingHom (by
    rw [hg, Pair.Hom.toRingHom_comp, hi, hr, ← IsScalarTower.algebraMap_eq A B (B ⊗[A] C)]
    exact RingHom.ext ι.commutes)
  have hij : i.comp r = j.comp g := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp, hj, hg, hi, hr,
      ← IsScalarTower.algebraMap_eq A B (B ⊗[A] C)]
    exact (RingHom.ext ι.commutes).symm
  have hp := recover hr hg hi heta hij AlgEquiv.refl (fun x ↦ by rw [hj]; rfl)
  refine ⟨W, i, j, heta, ?_, ?_,
    isPullback_ofPair_of_isCompletedPushout S.sheaf T.sheaf U.sheaf hE hp⟩
  · intro Y _ a b hab
    let _ : Algebra B Y := a.toAlgebra
    let _ : Algebra A Y := (a.comp r.toRingHom).toAlgebra
    have : IsScalarTower A B Y := IsScalarTower.of_algebraMap_eq' rfl
    let v : C →ₐ[A] Y := { b with commutes' := fun x ↦ DFunLike.congr_fun hab.symm x }
    refine ⟨(extension B v).toRingHom, ?_, ?_⟩
    · rw [hi]
      exact RingHom.ext (extension B v).commutes
    · rw [hj]
      ext x
      change extension B v (1 ⊗ₜ[A] x) = b x
      rw [extension_tmul, one_smul]
      rfl
  · intro hs
    have hh := (finite_surjective h).mp hs
    rw [hg, RingHom.faithfullyFlat_algebraMap_iff] at hh
    rw [finite_surjective heta, hi, RingHom.faithfullyFlat_algebraMap_iff]
    infer_instance

end ScottishEighteen.Patch.Chart
end
