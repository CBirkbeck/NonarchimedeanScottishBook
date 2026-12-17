module

public import LocalPerfectoid.Questions.Q21.RootStrict
import TauCeti.RingTheory.Huber.LocalizationTopology.PolynomialEvaluation

/-! # A one-variable description of Laurent neighbourhoods

The numerator 1 on the chart with denominator 1 is redundant. Substitute
1 into that polynomial variable; all other fractions are the same single
generator. This preserves membership of coefficients in each ideal power.
-/

@[expose] public section
noncomputable section

namespace ScottishTwentyOne.TameRoot

open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Localization
open Polynomial

variable {D : Type} [CommRing D] [TopologicalSpace D]
attribute [local instance] Classical.decEq

theorem exists_laurent_poly (P : PairOfDefinition D) (T : Finset D) (s f : D)
    (hT : (s = 1 ∧ T = {f, 1}) ∨ (f = 1 ∧ T = {1}))
    (n : ℕ) {x : Localization.Away s}
    (hx : x ∈ P.locIdealImage T s (Localization.Away s) n) :
    ∃ q : D[X], (∀ i, q.coeff i ∈ P.idealImage n) ∧
      aeval (divBy f s : Localization.Away s) q = x := by
  let S := Localization.Away s
  let R := ↥P.ringOfDefinition
  let u : S := divBy f s
  obtain ⟨p, hp, hpx⟩ := P.exists_aeval_eq_of_mem_locIdealImage T s S n hx
  let v : ↥T → R[X] := fun t ↦ if (t : D) = f then X else 1
  let F := MvPolynomial.aeval (R := R) v
  have hC : F.toRingHom.comp (MvPolynomial.C (σ := ↥T)) = C (R := R) := by
    ext a
    simp [F]
  have hF : F p ∈ Ideal.map (C (R := R)) (P.idealOfDefinition ^ n) := by
    rw [← hC, ← Ideal.map_map]
    exact Ideal.mem_map_of_mem _ hp
  refine ⟨(F p).map (algebraMap R D), fun i ↦ ?_, ?_⟩
  · rw [coeff_map]
    exact (P.mem_idealImage n).mpr ⟨_, Ideal.mem_map_C_iff.mp hF i, rfl⟩
  have he : (aeval (R := R) u).comp F =
      MvPolynomial.aeval (R := R) (fun t : ↥T ↦ (divBy (t : D) s : S)) := by
    ext t
    rw [AlgHom.comp_apply, show F (MvPolynomial.X t) = v t from MvPolynomial.aeval_X _ _,
      MvPolynomial.aeval_X]
    dsimp [v]
    split
    · rename_i ht
      rw [ht, aeval_X]
    · rename_i ht
      have ht' := t.property
      obtain ⟨hs, ht''⟩ : s = 1 ∧ (t : D) = 1 := by
        rcases hT with ⟨hs, h⟩ | ⟨hf, h⟩
        · exact ⟨hs, by simpa [h, ht] using ht'⟩
        · exact False.elim (ht (by simpa [h, hf] using ht'))
      rw [map_one, ht'', ← hs]
      simp
  rw [← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq R D S).symm]
  exact (DFunLike.congr_fun he p).trans hpx

theorem laurent_poly_mem (P : PairOfDefinition D) (T : Finset D) (s f : D)
    (hT : (s = 1 ∧ T = {f, 1}) ∨ (f = 1 ∧ T = {1}))
    (n : ℕ) {q : D[X]} (hq : ∀ i, q.coeff i ∈ P.idealImage n) :
    aeval (divBy f s : Localization.Away s) q ∈ P.locIdealImage T s (Localization.Away s) n := by
  have hf : f ∈ T := by
    rcases hT with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ ↦ ?_
  rw [Algebra.smul_def]
  obtain ⟨y, hy, hyi⟩ := (P.mem_idealImage n).mp (hq i)
  refine locIdealImage_mul_locSubring_subset P T s _ n (Set.mul_mem_mul ?_ ?_)
  · exact hyi ▸ algebraMap_mem_locIdealImage P T s _ hy
  exact pow_mem (divBy_mem_locSubring P T s _ hf) _

end ScottishTwentyOne.TameRoot
end
