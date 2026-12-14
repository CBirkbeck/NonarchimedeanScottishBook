module

public import LocalPerfectoid.Shared.MixedFrobenius
public import LocalPerfectoid.Shared.Problem28
public import Mathlib.NumberTheory.Padics.Complex

/-!
# Mixed characteristic strict vanishing and nonflatness

The scalar map is an isometry from the actual field K. All local rings
in the statement are completed rational localisations. The conclusion does
not include the separate stability theorem for mixed perfectoid algebras.
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook

open LocalPerfectoid.Sparse TauCeti TauCeti.Huber TauCeti.Perfectoid
open TauCeti.ValuationSpectrum Sparse.Coords.MixedModel

/-- Mixed-characteristic Problems 28 and 24 with a specified coefficient field. -/
def StrictVanishingOver (p : ℕ) (K : Type) [NontriviallyNormedField K] : Prop :=
  ∃ (B : Type) (_r : NormedCommRing B) (_d : IsDomain B) (_ch : CharZero B)
    (_u : IsUltrametricDist B) (_c : CompleteSpace B) (_t : IsTateRing B),
    IsPerfectoidTateRing p B ∧
    ∃ (σ : K →+* B) (z : B) (T : Finset B) (s : B),
      Isometry σ ∧ z ≠ 0 ∧ Isometry (fun a : B ↦ z * a) ∧
      IsClosed (Ideal.span ({z} : Set B) : Set B) ∧
      Ideal.span (T : Set B) = ⊤ ∧ IsUnit s ∧
      (rationalSubset (powerBoundedSubring B) T s).Nonempty ∧
      ∀ P : PairOfDefinition B,
        ∃ h : P.HasDenominatorPower T s (Localization.Away s),
          Nontrivial (ratLoc P T s h) ∧ algebraMap B (ratLoc P T s h) z = 0 ∧
          ¬ Module.Flat B (ratLoc P T s h)

set_option maxHeartbeats 1800000 in
theorem strictVanishingOfOuter {p : ℕ} [Fact p.Prime]
    {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [CharZero F] {A : Coords F p}
    (M : A.MixedModel) (σ : K →+* F) (hσ : Isometry σ) (hK : ∀ x, σ x ∈ A.K)
    (hperf : letI := M.tate_comparison true
             letI := complete_comparison (A := A) true
             IsPerfectoidTateRing p (comparisonRing A true)) : StrictVanishingOver p K := by
  let B := comparisonRing A true
  have hle : A.ring ≤ B := Subring.topologicalClosure_mono A.le_outer
  have : CompleteSpace B := complete_comparison (A := A) true
  have : IsTateRing B := M.tate_comparison true
  let j := σ.codRestrict B (fun a ↦ scalar_mem true (hK a))
  have hj : Isometry j := Isometry.of_dist_eq fun a b ↦ hσ.dist_eq a b
  let x : B := ⟨A.P.val 1, hle A.elP.property⟩
  let z : B := ⟨A.Z.val 1, hle A.z_mem⟩
  have h1 : InGrid p 1 := by simpa using InGrid.of_nat p 1
  have hz : ‖(z : F)‖ = 1 := M.norms.Z _ h1
  have hz0 : z ≠ 0 := norm_pos_iff.mp (show 0 < ‖z‖ from hz.symm ▸ zero_lt_one)
  have hi : Isometry fun a : B ↦ z * a := by
    apply Isometry.of_dist_eq
    intro a b
    change dist ((z : F) * (a : F)) ((z : F) * (b : F)) = dist (a : F) (b : F)
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hz, one_mul]
  have hx : ¬ IsUnit x := by
    intro h
    have he : A.P.val 1 * ((↑h.unit⁻¹ : B) : F) = 1 :=
      congrArg B.subtype h.unit.val_inv
    apply Coords.invP_not_mem_of_gauss M.gauss M.norms
    rw [inv_eq_of_mul_eq_one_right he]
    exact (↑h.unit⁻¹ : B).property
  have hd (n : ℕ) : ∃ y : B, ‖y‖ ≤ 1 ∧ z = x ^ n * y := by
    obtain ⟨y,hy,he⟩ := bounded_quotient M.norms n
    exact ⟨y,hy,Subtype.ext he⟩
  obtain ⟨T,s,hc,ht,hs,hn,hl⟩ := strict_data B x z hx hz0 hi hd
  exact ⟨B,inferInstance,inferInstance,B.subtype.charZero,inferInstance,inferInstance,
    inferInstance,hperf,j,z,T,s,hj,hz0,hi,hc,ht,hs,hn,hl⟩

theorem norm_p_Complex_lt_one (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ < 1 := by
  rw [← PadicComplex.coe_natCast, PadicComplex.norm_extends,
    ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p))]
  exact (PadicAlgCl.norm_extends p p).trans_lt Padic.norm_p_lt_one

end LocalPerfectoid.ScottishBook
