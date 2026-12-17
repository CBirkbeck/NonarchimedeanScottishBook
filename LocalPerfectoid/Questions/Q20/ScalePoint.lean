module
public import LocalPerfectoid.Questions.Q20.RegionValues
public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.Smoothing
import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.ResidueField
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean

/-! # Norm detection by multiplicative seminorms with a prescribed scale -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Scale
open TauCeti TauCeti.Huber IsUltrametricDist Topology

variable {A : Type} [NormedCommRing A] {c : ℝ}
    (u : Scale A c) (hc : 0 < c) (hc' : c < 1)
    (ha : IsPowMul (‖·‖ : A → ℝ))

include hc hc' ha in
/-- The power-multiplicative norm is attained on a normalized point. -/
theorem attain [IsUltrametricDist A] [Nontrivial A] (x : A) :
    ∃ v : MulRingSeminorm A, IsNonarchimedean v ∧ Continuous v ∧
      (∀ b : powerBoundedSubring A, v (b : A) ≤ 1) ∧ v (u.u : A) = c ∧
      (∀ a, v a ≤ ‖a‖) ∧ v x = ‖x‖ := by
  have hn : normRingSeminorm A ≠ 0 :=
    RingSeminorm.ne_zero_iff.mpr ⟨1, show ‖(1 : A)‖ ≠ 0 from norm_ne_zero_iff.mpr one_ne_zero⟩
  obtain ⟨v, hv, he⟩ := RingSeminorm.exists_mulRingSeminorm_le_and_apply_eq
    (ρ := normRingSeminorm A) ha hn x
  have hu : IsNonarchimedean (NormedField.toAbsoluteValue v.ResidueField) := by
    apply AbsoluteValue.isNonarchimedean_of_forall_natCast_le_one
    intro n
    change ‖(n : v.ResidueField)‖ ≤ 1
    rw [← map_natCast v.residueMap, v.norm_residueMap]
    apply (hv _).trans
    change ‖(n : A)‖ ≤ 1
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (norm_add_le_max _ _).trans (max_le ih (Scale.norm_one_le ha))
  have : IsUltrametricDist v.ResidueField := isUltrametricDist_of_isNonarchimedean_norm hu
  have hle (a : A) : v a ≤ ‖a‖ := hv a
  have hmap : Continuous v.residueMap :=
    AddMonoidHomClass.continuous_of_bound _ 1 (by
      intro a
      rw [v.norm_residueMap, one_mul]
      exact hle _)
  refine ⟨v, ?_, ?_, fun b ↦ (hle _).trans (((u.pseudo hc').isPowerBounded_iff_norm_le_one ha).mp
    (mem_powerBoundedSubring.mp b.property)), le_antisymm ((hle _).trans u.small) ?_, hle, he⟩
  · intro a b
    simpa only [← map_add, v.norm_residueMap]
      using norm_add_le_max (v.residueMap a) (v.residueMap b)
  · simpa only [v.norm_residueMap] using hmap.norm
  have h := mul_le_mul_of_nonneg_left ((hle _).trans u.large) (apply_nonneg v (u.u : A))
  rw [← map_mul, Units.mul_inv, map_one, ← div_eq_mul_inv, le_div_iff₀ hc, one_mul] at h
  exact h

include hc hc' ha in
/-- A normalized point test including the zero ring. -/
theorem norm_le [IsUltrametricDist A] {x : A} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ v : MulRingSeminorm A, IsNonarchimedean v → Continuous v →
      (∀ b : powerBoundedSubring A, v (b : A) ≤ 1) → v (u.u : A) = c →
      (∀ a, v a ≤ ‖a‖) → v x ≤ r) : ‖x‖ ≤ r := by
  cases subsingleton_or_nontrivial A with
  | inl h₀ => rwa [Subsingleton.elim x 0, norm_zero]
  | inr h₁ =>
    obtain ⟨v, hv, hc₁, hb, hu, hle, he⟩ := attain u hc hc' ha x
    exact he.ge.trans (h v hv hc₁ hb hu hle)

/-- Detection along a topological embedding in a product. -/
theorem norm_pair {B D : Type} [NormedCommRing B] [NormedCommRing D]
    (u : Scale A c) (v : Scale B c) (w : Scale D c) (hc : 0 < c) (hc' : c < 1)
    (ha : IsPowMul (‖·‖ : A → ℝ)) (hb : IsPowMul (‖·‖ : B → ℝ))
    (hd : IsPowMul (‖·‖ : D → ℝ)) (l : A →+* B) (r : A →+* D)
    (hl : l (u.u : A) = (v.u : B)) (hr : r (u.u : A) = (w.u : D))
    (he : IsInducing (l.prod r)) (x : A) : ‖x‖ = max ‖l x‖ ‖r x‖ := by
  have hp : IsPowMul (‖·‖ : B × D → ℝ) := by
    intro x n hn
    change max ‖x.1 ^ n‖ ‖x.2 ^ n‖ = (max ‖x.1‖ ‖x.2‖) ^ n
    rw [max_pow_of_nonneg (norm_nonneg _) (norm_nonneg _)]
    exact congrArg₂ max (hb _ hn) (hd _ hn)
  exact ((u.isometry (v.prod w) hc hc' ha hp (l.prod r) (Prod.ext hl hr) he).norm_map_of_map_zero
    (map_zero _) x).symm

end ScottishTwenty.Shell.Scale
end
