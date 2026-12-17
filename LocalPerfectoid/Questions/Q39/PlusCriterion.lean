module

public import LocalPerfectoid.Questions.Q39.Change
public import LocalPerfectoid.Questions.Q39.AffinoidCriterion
import TauCeti.RingTheory.Huber.RingOfDefinition

/-! # The criterion independent of the chosen plus ring

Admissibility can be read as generation of the unit ideal in the
ambient ring. The common multiplier can be any element of the model
that is invertible in the ambient ring. Both tests thus use only the
abstract inclusion of rings.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts

open TauCeti TauCeti.Huber Center.Fibre
open scoped Integral

namespace Change

variable {B : Type} [CommRing B] {R : Subring B}

/-- Test individual arrays. No distinguished scalar is needed. -/
def UnitTest (R : Subring B) (j : ℕ) : Prop :=
  ∃ w : R, IsUnit (w : B) ∧ Test R (w : B) j

/-- A single refinement for all cycles in all degrees, with exponent
one. Both lists need only generate the unit ideal of B. -/
def UnitEquations (R : Subring B) (j : ℕ) : Prop :=
  ∃ w : R, IsUnit (w : B) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → R), ideal (R.subtype ∘ g) = ⊤ →
      ∃ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ) (h : κ → R), ideal (R.subtype ∘ h) = ⊤ ∧
        ∀ (i : Fin j) (x : Cochains R ι (i.val + 2)), Entries g x → differential g _ x = 0 →
          ∃ y : Cochains R (ι × κ) (i.val + 1), Entries (combine g h) y ∧
            ∀ t, differential (combine g h) _ y t =
              w * ((∏ a, h (t a).2) * x (Prod.fst ∘ t))

variable [TopologicalSpace B] [IsTopologicalRing B] {π : R}
    (ho : IsOpen (R : Set B)) (hπ : IsPseudoUniformizer (π : B))

include ho hπ in
theorem unitTest_iff (j : ℕ) : UnitTest R j ↔ ∃ n : ℕ, PointTest π (π ^ n) j := by
  constructor
  · rintro ⟨w, hw, ht⟩
    obtain ⟨n, a, ha⟩ := power_dvd hπ ho w hw
    refine ⟨n, ?_⟩
    intro ι _ _ f hf i x
    obtain ⟨κ, hk, hn, h, hh, he⟩ := (test_iff ho hπ w j).mp ht f hf i x
    exact ⟨κ, hk, hn, h, hh, by rw [ha, mul_comm, mul_smul, map_smul, he, smul_zero]⟩
  rintro ⟨n, ht⟩
  exact ⟨π ^ n, by rw [Subring.coe_pow]; exact hπ.isUnit.pow _, (test_iff ho hπ _ _).mpr ht⟩

include ho hπ in
theorem unitEquations_iff [IsCoherentRing R] (j : ℕ) :
    UnitEquations R j ↔ UnitTest R j := by
  unfold UnitEquations UnitTest
  refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  rw [test_iff ho hπ, point_iff_one, ← equations_iff]
  constructor
  · intro h α _ _ f hf
    obtain ⟨β, hb, hn, g, hg, he⟩ := h f ((adm_iff ho hπ f).mp hf)
    exact ⟨β, hb, hn, g, (adm_iff ho hπ g).mpr hg, he⟩
  intro h α _ _ f hf
  obtain ⟨β, hb, hn, g, hg, he⟩ := h f ((adm_iff ho hπ f).mpr hf)
  exact ⟨β, hb, hn, g, (adm_iff ho hπ g).mp hg, he⟩

include ho in
theorem exists_pseudo [IsTateRing B] : ∃ a : R, IsPseudoUniformizer (a : B) := by
  obtain ⟨P, hP⟩ := exists_pairOfDefinition_ringOfDefinition_le ho
  obtain ⟨p, hp⟩ := P.exists_isPseudoUniformizer
  exact ⟨⟨_, hP p.property⟩, hp⟩

end Change

section Tate

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [CompleteSpace B] [T0Space B] [IsTateRing B] [IsStronglyNoetherian B]
    (S : Pair B) (P : PairOfDefinition B) (hP : P.ringOfDefinition ≤ S.plus)
    {R : Subring B} (hR : ∀ ⦃x⦄, x ∈ R → IsPowerBounded x) (ho : IsOpen (R : Set B))

include hR ho in
/-- Any open subring of power-bounded elements gives a purely algebraic
test for the positive integral cohomology of the given pair. -/
theorem pair_iff_unitTest (j : ℕ) :
    (∀ k : Fin j, ∃ u : S.plus, IsPseudoUniformizer (u : B) ∧
      ∀ z : cohomology S P hP (k.val + 1), u • z = 0) ↔ Change.UnitTest R j := by
  have h := S.isRingOfIntegralElements
  obtain ⟨a, ha⟩ := h.exists_isPseudoUniformizer
  obtain ⟨b, hb⟩ := Change.exists_pseudo ho
  exact (adic_iff_point h.isPowerBounded_of_mem hP (Integral.sheaf P hP h.isPowerBounded_of_mem)
    ha h.isOpen j).trans
      ((Change.exists_power_iff h.isOpen ho ha hb h.isPowerBounded_of_mem hR j).trans
      (Change.unitTest_iff ho hb j).symm)

include hR ho in
theorem pair_iff_unitEquations [IsCoherentRing R] (j : ℕ) :
    (∀ k : Fin j, ∃ u : S.plus, IsPseudoUniformizer (u : B) ∧
      ∀ z : cohomology S P hP (k.val + 1), u • z = 0) ↔ Change.UnitEquations R j := by
  obtain ⟨a, ha⟩ := Change.exists_pseudo ho
  exact (pair_iff_unitTest S P hP hR ho j).trans (Change.unitEquations_iff ho ha j).symm

/-- The cohomology bound is independent of both the plus ring and
the pair of definition. -/
theorem pair_independent (T : Pair B) (Q : PairOfDefinition B)
    (hQ : Q.ringOfDefinition ≤ T.plus) (j : ℕ) :
    (∀ k : Fin j, ∃ u : S.plus, IsPseudoUniformizer (u : B) ∧
      ∀ z : cohomology S P hP (k.val + 1), u • z = 0) ↔
    (∀ k : Fin j, ∃ u : T.plus, IsPseudoUniformizer (u : B) ∧
      ∀ z : cohomology T Q hQ (k.val + 1), u • z = 0) := by
  have h := S.isRingOfIntegralElements
  exact (pair_iff_unitTest S P hP h.isPowerBounded_of_mem h.isOpen j).trans
    (pair_iff_unitTest T Q hQ h.isPowerBounded_of_mem h.isOpen j).symm

end Tate

namespace Affinoid
open scoped _root_.NormedField Valued

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B] [CompleteSpace B]
    {d : ℕ} (q : Tate K d →ₐ[K] B) (hq : Function.Surjective q)
    {ϖ : 𝒪[K]} (hϖ : IsPseudoUniformizer (ϖ : K))
    [IsHuberRing B] (S : Pair B) (P : PairOfDefinition B) (hP : P.ringOfDefinition ≤ S.plus)

include q hq hP in
theorem plusSheaf : (Integral.sections P S.plus).IsSheaf := by
  have : IsTateRing B := IsTateRing.of_normedAlgebra K B
  have := (affinoid q hq).isStronglyNoetherian
  exact Integral.sheaf P hP S.isRingOfIntegralElements.isPowerBounded_of_mem

abbrev Hplus (k : ℕ) :=
  Integral.H S.isRingOfIntegralElements.isPowerBounded_of_mem hP (plusSheaf q hq S P hP) k

include hϖ in
theorem plus_iff_equations (j : ℕ) :
    (∀ k : Fin j, ∃ u : S.plus, IsPseudoUniformizer (u : B) ∧
      ∀ z : Hplus q hq S P hP (k.val + 1), u • z = 0) ↔
        ∃ N : ℕ, Equations (coeff q ϖ) ((coeff q ϖ) ^ N) j := by
  have : IsTateRing B := IsTateRing.of_normedAlgebra K B
  have := (affinoid q hq).isStronglyNoetherian
  have := coherent q hϖ
  refine (pair_iff_unitTest S P hP (powerBounded q hq) (isOpen_model q hq) j).trans ?_
  rw [Change.unitTest_iff (isOpen_model q hq) (pseudo q hϖ)]
  exact exists_congr fun _ ↦ (point_iff_one ..).trans (equations_iff ..).symm

end Affinoid
end ScottishThirtyNine.Charts
end
