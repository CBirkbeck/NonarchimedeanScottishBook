module

public import LocalPerfectoid.Questions.Q18.Dominance
public import Mathlib.RingTheory.Etale.Pi

/-! # Finite constant covers by disjoint sheets -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch.Chart

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.AdicSpace
open CategoryTheory TopologicalSpace

variable {A Y : Chart} {M : Type}

theorem sheet_open {s : Hom A Y} {i : Hom Y A}
    (hi : i.comp s = Pair.Hom.id A.pair) (e : Y.R)
    (he : i.toRingHom e = 1) (ht : ∀ y, y * e = s.toRingHom (i.toRingHom y) * e) :
    Open i (Subtype.val ⁻¹' rationalSubset Y.pair.plus {1} e) := by
  have hr : (Subtype.val ⁻¹' rationalSubset Y.pair.plus {1} e : Set Y.Val) ∈
      spaRationalFamily Y.pair.plus := by
    refine mem_spaRationalFamily_iff.mpr ⟨{1}, e, ?_, rfl⟩
    simp
  apply open_of_represents _ hr
  constructor
  · intro x
    rw [Set.mem_preimage, mem_rationalSubset_singleton_one_iff (i.spaComap x).property,
      Pair.Hom.spaComap_val, comap_vle, map_one, he, ← valuation_le_iff]
  · intro L _ _ _ _ _ _ _ Z a ha
    have hu : IsUnit (a.toRingHom e) := by
      apply isUnit_of_forall_comap_mem_rationalSubset (Aplus := Y.pair.plus) {1}
        Z.isRingOfIntegralElements
      intro x hx
      have hh := ha ⟨x, hx⟩
      rw [Set.mem_preimage, Pair.Hom.spaComap_val] at hh
      exact hh
    refine ⟨a.comp s, Pair.Hom.ext ?_, fun b hb ↦ ?_⟩
    · ext y
      apply hu.mul_right_cancel
      rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp, RingHom.comp_apply,
        RingHom.comp_apply, ← map_mul, ← map_mul, ← ht]
    · change b.comp i = a at hb
      rw [← hb, Pair.Hom.comp_assoc, hi, Pair.Hom.comp_id]

theorem sheets (A : Chart) [IsStablyUniform A.R] (M : Type) [Finite M] :
    ∃ (Y : Chart) (s : Hom A Y) (i : M → Hom Y A), s.IsFiniteEtale ∧
      (∀ m, PreAdicSpace.IsOpenImmersion (map (i m))) ∧
      (∀ m, map (i m) ≫ map s = 𝟙 A.X) ∧
      ∀ y : Y.X, ∃! m, y ∈ Set.range (map (i m)).base := by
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
  refine ⟨Y, s, i, hs, fun m ↦ (ho m).immersion,
    fun m ↦ by rw [← map_comp, he, map_id], ?_⟩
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

end ScottishEighteen.Patch.Chart
end
