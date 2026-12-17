module

public import LocalPerfectoid.Questions.Q20.SlopeSums
public import LocalPerfectoid.Questions.Q20.WeightedSlope

/-! # A pair of functions controlling an arbitrary principal vanishing locus

The same two functions realize the lower and upper bounds for every
continuous multiplicative seminorm, including those where p vanishes.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell

open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology
open scoped Pointwise

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]

local notation "S" => powerBoundedSubring A

omit [T2Space A] in
private theorem root_sum [IsUniform A] (π : A) (hp : IsPseudoUniformizer π)
    (u : ℕ → S) (j : ℕ) :
    Summable (fun i ↦ if i%2 = j then π ^ i * (u i : A) else 0) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  let b (i : ℕ) : S := if i%2 = j then u i else 0
  have h := IsUniform.isBounded_setOf_isPowerBounded (A := A)
  have hb : ∀ᶠ i in atTop, (b i : A) ∈ {a : A | IsPowerBounded a} :=
    Eventually.of_forall fun i ↦ mem_powerBoundedSubring.mp (b i).property
  apply (h.tendsto_mul hp.isTopologicallyNilpotent hb).congr'
  filter_upwards with i
  by_cases hi : i%2 = j <;> simp [b, hi]

variable (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

/-- The common slope can be made arbitrarily small by choosing a large
p-power. The scale can be any pseudouniformizer with compatible roots
and the standard divisibility property. -/
theorem two_slopes_at (x : S) (u : PseudoUniformizerRoots p A)
    (a : ℕ) (ha : 32 ≤ p ^ a) :
    ∃ y z : A, ∀ v : MulRingSeminorm A, IsNonarchimedean v → Continuous v →
      (∀ b : S, v (b : A) ≤ 1) → 0 < v (u.root 0) → v (u.root 0) < 1 →
      v (u.root 0) * v x.val ^ (2 / (p ^ a : ℝ)) ≤ max (v y) (v z) ∧
      max (v y) (v z) ≤ v x.val ^ (p ^ a : ℝ)⁻¹ := by
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  obtain ⟨D⟩ := Kummer.data_of_perfectoid p A
  have hd : u.rootPB 0 ∣ D.t 1 := by
    apply (IsIntegrallyClosedIn.pow_dvd_pow_iff hp.out.ne_zero
      (show IsUnit (algebraMap (S) A (u.rootPB 0)) by
        change IsUnit (u.rootPB 0).val
        rw [u.coe_rootPB]
        exact u.isPseudoUniformizer_root_zero.isUnit)).mp
    rw [show D.t 1 ^ p = D.t 0 from D.roots 0, ← D.e.isUnit.dvd_mul_left, ← D.base]
    exact u.rootPB_pow_dvd 0
  choose U hU using fun i : ℕ ↦ Fourier.Deep.exists_weighted_alt D x (u.rootPB 0) hd
    (fun k ↦ ⟨u.rootPB k, u.rootPB_pow k⟩) a (a * i) ha
  let f (i : ℕ) := (u.root 0) ^ i * (U i : A)
  let s (j i : ℕ) := if i%2 = j then f i else 0
  have hs (j : ℕ) : Summable (s j) := root_sum _ u.isPseudoUniformizer_root_zero U j
  refine ⟨∑' i, s 0 i, ∑' i, s 1 i, fun v hv hc hb hpos hlt ↦ ?_⟩
  let w : MulRingSeminorm (S) := {
    toFun b := v (b : A)
    map_zero' := map_zero v
    map_one' := map_one v
    map_mul' b c := map_mul v (b : A) (c : A)
    neg' b := map_neg_eq_map v (b : A)
    add_le' b c := map_add_le_add v (b : A) (c : A) }
  have hwv (a : S) : w a = v (a : A) := rfl
  have hw : IsNonarchimedean w := fun b c ↦ hv (b : A) (c : A)
  have he : w (u.rootPB 0) = v (u.root 0) := congrArg v (u.coe_rootPB 0)
  have hut (i : ℕ) := hU i w hw hb (he.symm ▸ hpos) (he.symm ▸ hlt)
  have hD : 8 ≤ (p : ℝ) ^ a := by exact_mod_cast (show 8 ≤ p ^ a by omega)
  apply two_series v hv hc (by linarith : 0 < (p : ℝ) ^ a) hD hpos hlt
    (apply_nonneg v x.val) (hb x) f s hs (fun _ _ ↦ rfl)
  · intro i
    unfold f
    rw [map_mul, map_pow]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hpos.le i)
    simpa only [pow_add, pow_mul, hwv] using (hut i).1
  · intro i hi
    unfold f
    rw [map_mul, map_pow]
    have hh : w (u.rootPB 0) ^ (p ^ (a + a * i)) ≤ w x := by
      rw [he, ← Real.rpow_natCast, Nat.cast_pow, pow_add, pow_mul]
      exact hi
    exact congrArg (fun z ↦ v (u.root 0) ^ i * z)
      (by simpa only [pow_add, pow_mul, hwv] using (hut i).2 hh)

include hp

theorem two_slopes_large (x : S) (a : ℕ) (ha : 32 ≤ p ^ a) :
    ∃ (π : A) (C : ℕ) (y z : A), IsPseudoUniformizer π ∧ p ^ a ≤ C ∧
      ∀ v : MulRingSeminorm A, IsNonarchimedean v → Continuous v →
      (∀ b : S, v (b : A) ≤ 1) → 0 < v π → v π < 1 →
      v π * v x.val ^ (2 / (C : ℝ)) ≤ max (v y) (v z) ∧
      max (v y) (v z) ≤ v x.val ^ (C : ℝ)⁻¹ := by
  obtain ⟨u⟩ := PseudoUniformizerRoots.nonempty (R := A) (p := p)
  obtain ⟨y, z, h⟩ := two_slopes_at p x u a ha
  exact ⟨u.root 0, p ^ a, y, z, u.isPseudoUniformizer_root_zero, le_rfl, by
    simpa only [Nat.cast_pow] using h⟩

theorem two_slopes_nat_large (x : S) (a : ℕ) (ha : 32 ≤ p ^ a) :
    ∃ (π : A) (C : ℕ) (y z : A), IsPseudoUniformizer π ∧ p ^ a ≤ C ∧
      ∀ v : MulRingSeminorm A, IsNonarchimedean v → Continuous v →
      (∀ b : S, v (b : A) ≤ 1) → 0 < v π → v π < 1 →
      v π ^ C * v x.val ^ 2 ≤ max (v y) (v z) ^ C ∧
      max (v y) (v z) ^ C ≤ v x.val := by
  obtain ⟨π, C, y, z, hπ, hC, h⟩ := two_slopes_large p x a ha
  refine ⟨π, C, y, z, hπ, hC, fun v hv hc hb hr hr' ↦ ?_⟩
  obtain ⟨hl, hu⟩ := h v hv hc hb hr hr'
  have hx := apply_nonneg v x.val
  have hC' : (C : ℝ) ≠ 0 := by exact_mod_cast (show C ≠ 0 by omega)
  constructor
  · have hh := pow_le_pow_left₀ (by positivity) hl C
    rw [mul_pow, ← Real.rpow_mul_natCast hx, div_mul_cancel₀ _ hC', Real.rpow_two] at hh
    exact hh
  · have hh := pow_le_pow_left₀ ((apply_nonneg v y).trans (le_max_left _ _)) hu C
    rwa [← Real.rpow_mul_natCast hx, inv_mul_cancel₀ hC', Real.rpow_one] at hh

theorem two_slopes (x : S) :
    ∃ (π : A) (C : ℕ) (y z : A), IsPseudoUniformizer π ∧ 32 ≤ C ∧
      ∀ v : MulRingSeminorm A, IsNonarchimedean v → Continuous v →
      (∀ b : S, v (b : A) ≤ 1) → 0 < v π → v π < 1 →
      v π * v x.val ^ (2 / (C : ℝ)) ≤ max (v y) (v z) ∧
      max (v y) (v z) ≤ v x.val ^ (C : ℝ)⁻¹ := by
  have ha : 32 ≤ p ^ 32 := (Nat.lt_pow_self hp.out.one_lt).le
  obtain ⟨π, C, y, z, hπ, hC, h⟩ := two_slopes_large p x 32 ha
  exact ⟨π, C, y, z, hπ, ha.trans hC, h⟩

theorem two_slopes_nat (x : S) :
    ∃ (π : A) (C : ℕ) (y z : A), IsPseudoUniformizer π ∧ 32 ≤ C ∧
      ∀ v : MulRingSeminorm A, IsNonarchimedean v → Continuous v →
      (∀ b : S, v (b : A) ≤ 1) → 0 < v π → v π < 1 →
      v π ^ C * v x.val ^ 2 ≤ max (v y) (v z) ^ C ∧
      max (v y) (v z) ^ C ≤ v x.val := by
  have ha : 32 ≤ p ^ 32 := (Nat.lt_pow_self hp.out.one_lt).le
  obtain ⟨π, C, y, z, hπ, hC, h⟩ := two_slopes_nat_large p x 32 ha
  exact ⟨π, C, y, z, hπ, ha.trans hC, h⟩

end ScottishTwenty.Shell
end
