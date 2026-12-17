module

public import LocalPerfectoid.Questions.Q37.RamifiedOrder
public import LocalPerfectoid.Questions.Q37.LaurentBase
public import LocalPerfectoid.Questions.Q37.InsideNil
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglyNoetherian

/-!
# A negative answer to the strongly noetherian variant of Problem 7

A uniform Tate domain with a noetherian ring of definition can have a
nonreduced rational localization. The completion of the chosen coefficient
domain at its singularity already has the inseparability defect.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtySeven.Ramified

open TauCeti TauCeti.Huber Filter Topology UniformSpace ScottishTwenty.Shell

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [T2Space A] [CompleteSpace A]
  [IsStronglyNoetherian A] [IsUniform A]

/-- A genuine completed rational localization at a single inequality
contains a nonzero square-zero element. -/
def HasSquareZeroChart (P : PairOfDefinition A) : Prop :=
  ∃ (f : A) (T : Finset A) (_ : (T : Set A) = {f, 1})
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)),
    let S := Localization.Away (1 : A)
    let hden := P.hasDenominatorPower_of_isOpen_span T 1 S hT
    letI := P.locUniformSpace T 1 S hden
    letI := P.isUniformAddGroup_locUniformSpace T 1 S hden
    letI := P.isTopologicalRing_locUniformSpace T 1 S hden
    ∃ z : Completion S, z ≠ 0 ∧ z ^ 2 = 0

theorem bad_chart (P : PairOfDefinition A) (j : orderRing →+* A)
    (hj : ∀ r, j r ∈ P.ringOfDefinition) (hxy : ¬ j x ∣ j y) :
    HasSquareZeroChart P ∧ ¬ IsStablyUniform A := by
  classical
  have hb (r) : IsPowerBounded (j r) :=
    mem_powerBoundedSubring.mp (P.le_powerBoundedSubring (hj r))
  have hs (n : ℕ) :
      ∃ b : A, IsPowerBounded b ∧ (j y - j x * j (truncation n)) ^ 2 = (j x ^ n) ^ 2 * b := by
    obtain ⟨b, he⟩ := approx_square n
    exact ⟨j b, hb b, by simpa only [map_pow, map_mul, map_sub] using congrArg j he⟩
  refine ⟨?_, fun _ ↦ hxy (dvd_of_stable (j x) (j y) 2 (by decide)
    (fun n ↦ ⟨j (truncation n), hs n⟩))⟩
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  let u := hπ.isUnit.unit
  let f : A := j x * ↑u⁻¹
  let T : Finset A := {f, 1}
  have hT : IsOpen (Ideal.span (T : Set A) : Set A) := by
    rw [(Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (show (1 : A) ∈ (T : Set A) by simp [T]))]
    exact isOpen_univ
  refine ⟨f, T, by simp [T], hT, ?_⟩
  let S := Localization.Away (1 : A)
  let hden := P.hasDenominatorPower_of_isOpen_span T 1 S hT
  let _ := P.locUniformSpace T 1 S hden
  have _ := P.isUniformAddGroup_locUniformSpace T 1 S hden
  have _ := P.isTopologicalRing_locUniformSpace T 1 S hden
  have _ := P.isHuberRing_locUniformSpace T 1 S hden
  apply nil_inside u hπ.isTopologicallyNilpotent (j x) (j y) _
    (canonical_inside f P S hden) hxy 2 (by decide) (fun n ↦ j (truncation n)) hs
  intro n
  obtain ⟨c, hc⟩ := truncation_step n
  exact ⟨j c, hb c, by simpa only [map_pow, map_mul, map_sub] using congrArg j hc⟩

theorem uniform_not_stable :
    ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
      (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
      (_ : IsDomain B) (_ : IsUniform B) (_ : IsStronglyNoetherian B)
      (P : PairOfDefinition B),
      IsNoetherianRing P.ringOfDefinition ∧ IsSheafyRing B ∧
      HasSquareZeroChart P ∧ ¬ IsStablyUniform B := by
  obtain ⟨B, _, _, _, _, _, _, _, _, _, _, P, j, hP, hj, hd⟩ := base (↥orderRing)
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    P, hP, isSheafyRing_of_isStronglyNoetherian, bad_chart P j hj (fun h ↦ not_dvd (hd _ _ h))⟩

end ScottishThirtySeven.Ramified
