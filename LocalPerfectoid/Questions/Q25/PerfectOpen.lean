module
public import LocalPerfectoid.Questions.Q25.RationalEvaluation

/-! # Perfectoid residue fields on arbitrary open affinoids in perfectoid spaces -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (hS : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)

variable (p : ℕ) [Fact p.Prime] {X : PreAdicSpace.{0}}

include hS in
/-- A point on any complete sheafy Tate chart in a perfectoid space has
perfectoid completed residue field. The chart itself need not be perfectoid. -/
theorem perfectAt_open (w : aff S Q hQ ⟶ X) [IsOpenImmersion w]
    (hX : IsPerfectoidSpace p X) (y : spa S.plus) : PerfectAt S p y := by
  obtain ⟨U, hU, hy⟩ := hX.2.2 (w.base y)
  obtain ⟨C, _, _, _, _, _, _, _, hC, R, hR, W, hW, ⟨φ⟩⟩ := (mem_propOpens_iff _).mp hU
  let v := φ.inv ≫ X.ofRestrict U.isOpenEmbedding
  let z : spa R.plus := φ.hom.base ⟨w.base y, hy⟩
  have hz : v.base z = w.base y := by
    let a : X.restrict U.isOpenEmbedding := ⟨w.base y, hy⟩
    exact congrArg (fun f ↦ (X.ofRestrict U.isOpenEmbedding).base (f.base a)) φ.hom_inv_id
  let O := (Opens.map v.base).obj ⟨Set.range w.base, w.isOpenEmbedding.isOpenMap.isOpen_range⟩
  have hz' : z ∈ O := ⟨y, hz.symm⟩
  obtain ⟨D, _, _, _, _, _, _, _, T, P, hP, u, hu, ⟨t, ht⟩, ho, hD, _⟩ :=
    rational_at R hR W hW z O hz'
  have hD' : IsPerfectoidTateRing p D := hD p hC
  let l := u ≫ v
  have hl : Set.range l.base ⊆ Set.range w.base := by
    rintro _ ⟨a, rfl⟩
    exact ho (Set.mem_range_self a)
  let d := IsOpenImmersion.lift w l hl
  have hd : d ≫ w = l := IsOpenImmersion.lift_fac _ _ _
  let V := (Opens.map w.base).obj ⟨Set.range l.base, l.isOpenEmbedding.isOpenMap.isOpen_range⟩
  have hy' : y ∈ V := ⟨t, (congrArg v.base ht).trans hz⟩
  obtain ⟨E, _, _, _, _, _, _, _, L, N, hN, a, _, _, ha, _, g, hg, he⟩ :=
    rational_at S hS Q hQ y V hy'
  let b := a ≫ w
  have hb : Set.range b.base ⊆ Set.range l.base := by
    rintro _ ⟨x, rfl⟩
    exact ha (Set.mem_range_self x)
  let j := IsOpenImmersion.lift l b hb
  have hj : j ≫ d = a := by
    apply (cancel_mono w).mp
    rw [Category.assoc, hd]
    exact IsOpenImmersion.lift_fac _ _ _
  let β := (presentationLimitHomPairHom Q P S T hQ hP d).toRingHom
  let α := presentationLimitHomPairHom P N T L hP hN j
  let F := g.comp α.toRingHom
  have hF : Continuous F := hg.comp α.continuous_toRingHom
  have hβ : F.comp β = residueFieldCompletionMap y.val := by
    rw [← he, ← hj, presentationLimitHomPairHom_comp Q P N S T L hQ hP hN, Pair.Hom.toRingHom_comp]
    rfl
  have hβ' (x : B) : F (β x) = residueFieldCompletionMap y.val x := RingHom.congr_fun hβ x
  let H := (residueFieldValuation y.val).Completion
  have hcont := ((mem_spa_iff _ _).mp y.property).1
  let _ := (isAnalyticPoint_of_isTateRing y.val).isTateRing_residueFieldCompletion hcont
  have : IsUniform H := uniform_valued_tate
  apply dense_fractions p F hF
  apply (dense_ratios y.val).mono
  rintro _ ⟨x, c, hc, rfl⟩
  refine ⟨β x, β c, ?_, ?_⟩
  · rw [hβ']
    exact isUnit_iff_ne_zero.mpr hc
  · rw [hβ', hβ', div_mul_cancel₀ _ hc]

end ScottishTwentyFive.Eventual.Rigid
end
