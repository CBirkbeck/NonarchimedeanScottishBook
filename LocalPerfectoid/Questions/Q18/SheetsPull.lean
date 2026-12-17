module

public import LocalPerfectoid.Questions.Q18.BaseModel

/-! # Split pullbacks are finite constant covers -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open scoped TensorProduct
variable
    {A B C : Chart}
open Chart (Sheets sheet_open)

theorem sheets_pull [IsStablyUniform A.R] [Algebra B.R A.R] [Algebra B.R C.R]
    {g : Hom B C} {l : Hom B A} (hg : g.IsFiniteEtale)
    (hg' : g.toRingHom = algebraMap B.R C.R) (hl' : l.toRingHom = algebraMap B.R A.R)
    {M : Type} [Finite M] (e : A.R ⊗[B.R] C.R ≃ₐ[A.R] M → A.R) :
    ∃ (Y : Chart) (s : Hom A Y) (v : Hom C Y), s.IsFiniteEtale ∧ Nonempty (Sheets (map s) M) ∧
      IsPullback (morphism s) (morphism v) (morphism l) (morphism g) := by
  classical
  let _ := Fintype.ofFinite M
  let T := M → A.R
  let _ := moduleTopology A.R T
  have : IsModuleTopology A.R T := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing A.R T
  let _ := IsTopologicalAddGroup.rightUniformSpace T
  have : IsUniformAddGroup T := isUniformAddGroup_of_addCommGroup
  have : IsTateRing T := IsTateRing.of_isModuleTopology (A := A.R)
  have : Module.FinitePresentation A.R T :=
    Module.FinitePresentation.of_finite_of_finitePresentation A.R _
  have : Module.Projective A.R T := Module.Flat.projective_of_finitePresentation
  obtain ⟨_, _⟩ := (isNaturallyComplete_iff (A := A.R) (M := T)).mp
    IsNaturallyComplete.of_projective
  have : IsStablyUniform T := ScottishNine.stablyUniform_finite_etale_complete (A := A.R)
  let E := A.pair.finiteAlgebra T
  let Y : Chart :=
    ⟨T, E, isSheafyForEveryPresentation_of_isStablyUniform E.isRingOfIntegralElements⟩
  let s : Hom A Y := Pair.finiteAlgebra.algebraHom A.pair T
  have hs : s.IsFiniteEtale := Pair.finiteAlgebra.isFiniteEtale_algebraHom A.pair T
  have hs' : s.toRingHom = algebraMap A.R T := Pair.finiteAlgebra.algebraHom_toRingHom A.pair T

  let χ : C.R →ₐ[B.R] T := (e.restrictScalars B.R).toAlgHom.comp Algebra.TensorProduct.includeRight
  obtain ⟨v, hv⟩ := hg.exists_hom (s.comp l) χ.toRingHom (by
    rw [hg', Pair.Hom.toRingHom_comp, hs', hl', ← IsScalarTower.algebraMap_eq B.R A.R T]
    exact RingHom.ext χ.commutes)
  have comm : s.comp l = v.comp g := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp, hv, hg', hs', hl',
      ← IsScalarTower.algebraMap_eq B.R A.R T]
    exact (RingHom.ext χ.commutes).symm
  have hp := recover hl' hg' hs' hs comm e (fun x ↦ by rw [hv]; rfl)
  refine ⟨Y, s, v, hs, ?_,
    isPullback_ofPair_of_isCompletedPushout B.sheaf A.sheaf C.sheaf Y.sheaf hp⟩
  let ev (m : M) : T →ₐ[A.R] A.R := Pi.evalAlgHom A.R _ m
  choose i hi using fun m ↦ hs.exists_hom (Pair.Hom.id A.pair) (ev m).toRingHom (by
    rw [hs', Pair.Hom.toRingHom_id]; exact RingHom.ext (fun _ ↦ rfl))
  have he (m : M) : (i m).comp s = Pair.Hom.id A.pair := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, hi, hs', Pair.Hom.toRingHom_id]
    exact RingHom.ext (fun _ ↦ rfl)
  let e (m : M) : T := fun n ↦ if m = n then 1 else 0
  have ho (m : M) : Open (i m) (Subtype.val ⁻¹' rationalSubset Y.pair.plus {1} (e m)) := by
    apply sheet_open (he m)
    · rw [hi]; change e m m = 1; simp [e]
    · intro y
      rw [hi, hs']
      funext n
      change y n * e m n = y m * e m n
      by_cases hm : m = n <;> simp [e, hm]
  refine ⟨{
    i := fun m ↦ map (i m)
    imm := fun m ↦ (ho m).immersion
    ret := fun m ↦ by rw [← map_comp, he, Chart.map_id]
    fibre := ?_ }⟩
  intro y
  obtain ⟨m, w, hw⟩ := exists_comap_evalRingHom_eq (Y.point y).val
  have hm : ∀ n, y ∈ Set.range (map (i n)).base ↔ n = m := by
    intro n
    rw [(ho n).image, Set.mem_preimage, Set.mem_preimage,
      mem_rationalSubset_singleton_one_iff (Y.point y).property, ← hw, comap_vle, map_one]
    change w.toValuativeRel.vle 1 (if n = m then 1 else 0) ↔ _
    by_cases hn : n = m
    · rw [ite_eq_left hn, ← valuation_le_iff]
      simp [hn]
    · rw [ite_eq_right hn]
      exact iff_of_false w.toValuativeRel.not_vle_one_zero hn
  exact ⟨m, (hm m).mpr rfl, fun n ↦ (hm n).mp⟩

end ScottishEighteen.Affinoid.Site
end
