module
public import LocalPerfectoid.Questions.Q15.IntegerValue
public import LocalPerfectoid.Questions.Q15.ChainsInduction
public import LocalPerfectoid.Questions.Q15.Witt
public import TauCeti.RingTheory.Coherent.Bezout
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Coherence with spherical completeness only after completion -/

@[expose] public section
noncomputable section
namespace ScottishFifteen
open TauCeti UniformSpace WittVector Function
open scoped NormedField Valued

set_option maxHeartbeats 1200000

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
  [SphericallyCompleteSpace (Completion K)] (hK : ∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r)

include hK in
theorem chains_integer : BoundedChains (Valued.integer K) :=
  boundedChains_of_ideals (boundedIdeals_integer K hK)

include hK in
/-- Completeness in the source refers to the principal adic topology.
The residue valuation ring can be incomplete in its valuation topology. -/
theorem coherent_integer {A : Type} [CommRing A] (π : A) (hr : π ∈ nonZeroDivisors A)
    [IsAdicComplete (Ideal.span {π}) A] (φ : A →+* Valued.integer K)
    (hs : Surjective φ) (hφ : ∀ x, φ x = 0 ↔ π ∣ x) :
    IsCoherentRing A :=
  coherent π hr φ hs hφ (chains_integer K hK)

include hK in
theorem witt_integer (p : ℕ) [Fact p.Prime] [CharP (Valued.integer K) p]
    [PerfectRing (Valued.integer K) p] : IsCoherentRing (WittVector p (Valued.integer K)) :=
  witt p (chains_integer K hK)

end ScottishFifteen

namespace LocalPerfectoid.ScottishBook
open TauCeti UniformSpace WittVector Function ScottishFifteen
open scoped NormedField Valued

/-- The positive case of Problem 15, including incomplete valuation fields. -/
theorem problem15 (p : ℕ) [Fact p.Prime] (V : Type) [CommRing V] [IsDomain V]
    [CharP V p] [PerfectRing V p] (K : Type) [NontriviallyNormedField K]
    [IsUltrametricDist K] [Algebra V K] [IsFractionRing V K]
    [SphericallyCompleteSpace (Completion K)]
    (hv : ∀ x : K, ‖x‖ ≤ 1 ↔ ∃ v : V, algebraMap V K v = x)
    (hK : ∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r) : IsCoherentRing (WittVector p V) := by
  let i : V →+* Valued.integer K :=
    (algebraMap V K).codRestrict (Valued.integer K) fun a ↦
      Valued.integer.mem_iff_norm_le_one.mpr ((hv _).mpr ⟨a,rfl⟩)
  have hi : Injective i := fun a b h ↦ IsFractionRing.injective V K (congrArg Subtype.val h)
  have hs : Surjective i := by
    intro x
    obtain ⟨v,hv'⟩ := (hv x).mp (Valued.integer.mem_iff_norm_le_one.mp x.property)
    exact ⟨v,Subtype.ext hv'⟩
  have hp : (p : WittVector p V) ∈ nonZeroDivisors (WittVector p V) :=
    mem_nonZeroDivisors_iff_right.mpr eq_zero_of_p_mul_eq_zero
  apply coherent_integer K hK _ hp (i.comp constantCoeff) (hs.comp (constantCoeff_surjective p))
  intro x
  rw [RingHom.comp_apply,← map_zero i,hi.eq_iff,← RingHom.mem_ker,ker_constantCoeff,
    Ideal.mem_span_singleton]

end LocalPerfectoid.ScottishBook
end
