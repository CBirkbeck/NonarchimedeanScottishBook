module

public import LocalPerfectoid.Questions.Q30.Point
public import LocalPerfectoid.Questions.Q30.Strong
public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.LocallyNoetherian
public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.VerticalGeneralization
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglyNoetherian
public import TauCeti.Topology.Category.TopCommRingCat.CompleteSeparated.Limits
public import Mathlib.RingTheory.Valuation.RankOne
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# The rank-one point and the affinoid adic space

The point comes from a real-valued norm. Its canonical valuation has rank
one since a topologically nilpotent unit rules out rank zero. For a strongly
noetherian Tate ring the completed rational sections already form a sheaf.
The nonnoetherian stalk is therefore a local ring of an analytic affinoid
adic space.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TopologicalSpace CategoryTheory

section Point

variable {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  [IsTateRing B] {Bp : Subring B}

/-- Rank at most one on a Tate spectrum implies rank exactly one. -/
theorem rank_one_of_le_one (y : spa Bp)
    (hr : @ValuativeRel.IsRankLeOne B _ y.val.toValuativeRel) :
    Nonempty y.val.valuation.RankOne := by
  let := y.val.toValuativeRel
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
  have hc := (isContinuous_def y.val).mp ((mem_spa_iff Bp _).mp y.property).1
  have : ValuativeRel.IsNontrivial B :=
    ⟨y.val.valuation π, (hπ.isUnit.map y.val.valuation).ne_zero,
      (hc.lt_one_of_isTopologicallyNilpotent hπ.isTopologicallyNilpotent).ne⟩
  rw [valuation_def]
  exact ⟨inferInstance⟩

theorem norm_point_rank_one {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    (hBp : ∀ ⦃a⦄, a ∈ Bp → IsPowerBounded a) (ρ : B →+* K) (hρ : Continuous ρ) :
    Nonempty (point hBp ρ hρ).val.valuation.RankOne := by
  apply rank_one_of_le_one
  apply isRankLeOne_comap ρ (v := (normSpaPoint K).val)
  rw [coe_normSpaPoint]
  exact isRankLeOne_ofValuation _

end Point

section Sheaf

variable {B : Type} [CommRing B] [UniformSpace B] [IsTopologicalRing B]
  [IsTateRing B] [IsStronglyNoetherian B] {Bp : Subring B}

/-- Every pair of definition works, even if its ring of definition is
not contained in the chosen open subring of power-bounded elements. -/
theorem topological_sheaf (P : PairOfDefinition B) (ho : IsOpen (Bp : Set B))
    (hb : ∀ ⦃a⦄, a ∈ Bp → IsPowerBounded a) :
    Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Bp)) (presentationLimitPresheaf P Bp) := by
  obtain ⟨Q, hQ⟩ := exists_pairOfDefinition_ringOfDefinition_le ho
  exact (isSheaf_presentationLimitPresheaf_iff_of_ringEquiv (P := Q) (P' := P)
    (RingEquiv.refl B) continuous_id continuous_id (Subring.map_id Bp)).mp
      (isSheaf_presentationLimitPresheaf_of_isStronglyNoetherian Q hQ hb)

/-- The presheaf in which the derivation obstruction was proved is a
sheaf of commutative rings on all opens. -/
theorem ring_sheaf (P : PairOfDefinition B) (ho : IsOpen (Bp : Set B))
    (hb : ∀ ⦃a⦄, a ∈ Bp → IsPowerBounded a) :
    (presentationLimitPresheafInCommRingCat P Bp).IsSheaf := by
  rw [presentationLimitPresheafInCommRingCat_def]
  exact Presheaf.isSheaf_comp_of_isSheaf (Opens.grothendieckTopology _)
    (presentationLimitPresheaf P Bp ⋙ TopCommRingCat.isCompleteSeparated.ι)
    (forget₂ TopCommRingCat CommRingCat)
    (Presheaf.isSheaf_comp_of_isSheaf (Opens.grothendieckTopology _)
      (presentationLimitPresheaf P Bp) TopCommRingCat.isCompleteSeparated.ι
      (topological_sheaf P ho hb))

end Sheaf

namespace Annulus
variable (F : Type) [Field F]
local instance : NontriviallyNormedField (Fibre F Radii.b) := field Radii.irrational_b

theorem rank_one : Nonempty (x F).val.valuation.RankOne :=
  norm_point_rank_one _ _ _

variable [IsStronglyNoetherian (A F)]

theorem sheafy : IsSheafyRing (A F) :=
  isSheafyRing_of_isStronglyNoetherian

theorem sheafy_every {Ap : Subring (A F)} (hp : IsRingOfIntegralElements Ap) :
    IsSheafyForEveryPresentation Ap :=
  isSheafyForEveryPresentation_of_isStronglyNoetherian hp

/-- The original sheaf of rings and its local ring at the rank-one point. -/
theorem analytic_stalk (P : PairOfDefinition (A F)) :
    let O := presentationLimitPresheafInCommRingCat P (powerBoundedSubring (A F))
    O.IsSheaf ∧ IsLocalRing (O.stalk (x F)) ∧ ¬IsNoetherianRing (O.stalk (x F)) := by
  have hb : ∀ ⦃a⦄, a ∈ powerBoundedSubring (A F) → IsPowerBounded a :=
    fun _ ha ↦ mem_powerBoundedSubring.mp ha
  exact ⟨ring_sheaf P (isOpen_powerBoundedSubring _) hb,
    isLocalRing_stalk_presentationLimitPresheafInCommRingCat hb P.le_powerBoundedSubring _,
    stalk P hb⟩

/-- The very same point and stalk in Tau Ceti's category of adic spaces.
The plus ring is arbitrary, subject only to the usual Huber pair conditions
and compatibility with the presentation. -/
theorem affinoid_stalk (S : Pair (A F)) (P : PairOfDefinition (A F))
    (hP : P.ringOfDefinition ≤ S.plus) :
    let h := S.isRingOfIntegralElements.isPowerBounded_of_mem
    let y := point h (inputs F).coordinates.ρ (inputs F).coordinates.continuous_scalar
    let X := AdicSpace.ofPresentation S P hP
      (topological_sheaf P S.isRingOfIntegralElements.isOpen h)
    X.IsAnalytic ∧ X.obj.isStronglyNoetherianAffinoid ∧
      Nonempty y.val.valuation.RankOne ∧ y.val.supp = ⊥ ∧
      ¬IsNoetherianRing (X.obj.toRingPresheafedSpace.presheaf.stalk y) := by
  let h := S.isRingOfIntegralElements.isPowerBounded_of_mem
  have hs := topological_sheaf P S.isRingOfIntegralElements.isOpen h
  refine ⟨AdicSpace.IsAnalytic.spa P S.plus h hP hs,
    PreAdicSpace.isStronglyNoetherianAffinoid_presentationLimitPreAdicSpace S P hP,
    norm_point_rank_one h _ _, ?_, ?_⟩
  · unfold point
    dsimp only
    rw [supp_comap, supp_eq_valuation_supp]
    ext z
    rw [Ideal.mem_comap, Valuation.mem_supp_iff, Ideal.mem_bot]
    exact (map_eq_zero _).trans (map_eq_zero_iff _ faithful)
  · have hn := stalk P h
    rw [presentationLimitPresheafInCommRingCat_def] at hn
    exact hn

/-- Every ring of integral elements on the example gives an analytic
strongly noetherian affinoid adic space with a nonnoetherian stalk. -/
theorem adic_counterexample (p : ℕ) [Fact p.Prime] (S : Pair (A (ZMod p))) :
    ∃ (P : PairOfDefinition (A (ZMod p))) (hP : P.ringOfDefinition ≤ S.plus)
      (hs : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
        (presentationLimitPresheaf P S.plus)),
      let X := AdicSpace.ofPresentation S P hP hs
      X.IsAnalytic ∧ X.obj.isStronglyNoetherianAffinoid ∧
        ∃ y : spa S.plus, Nonempty y.val.valuation.RankOne ∧ y.val.supp = ⊥ ∧
          ¬IsNoetherianRing (X.obj.toRingPresheafedSpace.presheaf.stalk y) := by
  have := strongly_noetherian (F := ZMod p) p
  obtain ⟨P, hP⟩ := exists_pairOfDefinition_ringOfDefinition_le S.isRingOfIntegralElements.isOpen
  obtain ⟨ha, hn, hy⟩ := affinoid_stalk (ZMod p) S P hP
  exact ⟨P, hP, topological_sheaf P S.isRingOfIntegralElements.isOpen
    S.isRingOfIntegralElements.isPowerBounded_of_mem, ha, hn, _, hy⟩

end Annulus
end ScottishThirty
end
