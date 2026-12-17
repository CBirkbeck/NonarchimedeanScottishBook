module

public import LocalPerfectoid.Questions.Q18.Joint
public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.Affinoid

/-! # Base change of finite étale charts as a pullback of adic spaces -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch.Chart

open TauCeti TauCeti.Huber TauCeti.AdicSpace CategoryTheory TensorProduct

abbrev XSpace (T : Chart) := ofPair T.pair T.sheaf
abbrev morphism {S T : Chart} (f : Hom S T) : T.XSpace ⟶ S.XSpace :=
  comapOfPair S.sheaf T.sheaf f

/-- Base change along a finite étale pair over a stably uniform chart.
The square is a pullback in the ambient category of adic spaces. -/
theorem pull {S T U : Chart} [IsStablyUniform T.R] (r : Hom S T) (g : Hom S U)
    (h : g.IsFiniteEtale) :
    ∃ (W : Chart) (i : Hom T W) (j : Hom U W), i.IsFiniteEtale ∧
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
  exact ⟨W, i, j, heta, isPullback_ofPair_of_isCompletedPushout S.sheaf T.sheaf U.sheaf hE hp⟩

end ScottishEighteen.Patch.Chart
end
