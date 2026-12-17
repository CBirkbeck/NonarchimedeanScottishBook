module

public import LocalPerfectoid.Questions.Q20.ExtensionZero

/-! # Bounds on each Laurent shell from two normalized point estimates -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Regions
open TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped TauCeti.TopCommRingCat

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T2Space A] [IsTateRing A]

/-- The outer inequality on the annulus, in terms of an integral
multiplier. This avoids imposing any extra hypothesis on the point. -/
lemma annulus_factor (P : PairOfDefinition A) (π : Aˣ) (d : A) (n : ℕ → ℕ) (i : ℕ) :
    ∃ b : E P π d n i, a P π d n i d * b = (a P π d n i (π : A)) ^ (n i) ∧
      IsPowerBounded b := by
  obtain ⟨w, hw, hw'⟩ := (base_exterior P π d (n i)).2.1
  let g := sectionMap (outer P π d (n i))
  have eq : ratio π d (n i) * (π : A) ^ (n i) = d := by
    rw [ratio, mul_assoc, ← Units.val_pow_eq_pow_val, Units.inv_mul, mul_one]
  have hg : g d * w = g (π : A) ^ (n i) := by
    rw [← congrArg g eq, map_mul, mul_right_comm, hw, one_mul, map_pow]
  let j := res (annulus_outer P π d n i)
  refine ⟨j w, ?_, hw'.map_of_isTateRing (res_cont _).continuousAt⟩
  have h := congrArg j hg
  rw [map_mul, map_pow] at h
  unfold j g at h
  rwa [res_apply, res_apply] at h

private lemma larger_on_shell {c u v : ℝ} {i C : ℕ} (hc : 0 < c) (hc' : c < 1)
    (hC : 0 < C) (hv : 0 ≤ v) (h : c ^ C * u ^ 2 ≤ v ^ C)
    (hu : c ^ (C * (i + 1)) ≤ u) : c ^ (2 * i + 4) < v := by
  apply (pow_lt_pow_iff_left₀ (by positivity) hv hC.ne').mp
  calc
    _ < c ^ C * (c ^ (C * (i + 1))) ^ 2 := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      exact pow_lt_pow_right_of_lt_one₀ hc hc' (by nlinarith)
    _ ≤ c ^ C * u ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hu _) (by positivity)
    _ ≤ _ := h

/-- For the two functions satisfying the global scalar bounds, each
shell has a uniform norm bound and an explicit strict lower point bound. -/
theorem shell_bounds (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) (P : PairOfDefinition A) (π : Aˣ)
    (d y t : A) (hπ : IsTopologicallyNilpotent (π : A)) {C : ℕ}
    (hC : 32 ≤ C) (hd : IsPowerBounded d)
    (h : ∀ v : MulRingSeminorm A, IsNonarchimedean v → Continuous v →
      (∀ b : powerBoundedSubring A, v (b : A) ≤ 1) → v (π : A) = c →
      c ^ C * v d ^ 2 ≤ max (v y) (v t) ^ C ∧ max (v y) (v t) ^ C ≤ v d)
    (i : ℕ) :
    let n := fun j : ℕ ↦ C * (j + 1)
    letI := normE p hc hc' P π d n hπ
    ‖a P π d n i d‖ ≤ c ^ (C * i) ∧
      max ‖a P π d n i y‖ ‖a P π d n i t‖ ≤ c ^ i ∧
      ∀ v : MulRingSeminorm (E P π d n i), IsNonarchimedean v → Continuous v →
        (∀ b : powerBoundedSubring (E P π d n i), v (b : E P π d n i) ≤ 1) →
        v (a P π d n i (π : A)) = c →
        c ^ (2 * i + 4) < max (v (a P π d n i y)) (v (a P π d n i t)) := by
  let n := fun j : ℕ ↦ C * (j + 1)
  let := normE p hc hc' P π d n hπ
  have : ∀ i, IsUltrametricDist (E P π d n i) :=
    fun i ↦ gauge_ultra p π hπ hc hc' _ (annulus_open P π d n i)
  let s := fun i ↦ gaugeScale p π hπ hc hc' _ (annulus_open P π d n i)
  have hp := fun i ↦ gauge_pow p π hπ hc hc' _ (annulus_open P π d n i)
  let f := a P π d n
  have hf (j : ℕ) : Continuous (f j) := sectionMap_continuous _
  have hd' (j : ℕ) : ‖f j d‖ ≤ c ^ (C * j) := by
    cases j with
    | zero =>
      rw [Nat.mul_zero, pow_zero]
      exact (((s 0).pseudo hc').isPowerBounded_iff_norm_le_one (hp 0)).mp
        (hd.map_of_isTateRing (hf 0).continuousAt)
    | succ j => exact annulus_bound p hc hc' P π d n hπ j
  have hC' : 0 < C := by omega
  have small (x : A) (hx : x = y ∨ x = t) : ‖f i x‖ ≤ c ^ i := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (pow_nonneg hc.le _) hC'.ne').mp
    rw [← pow_mul, Nat.mul_comm]
    apply le_trans _ (hd' i)
    rw [← one_mul ‖f i d‖]
    refine norm_power_mul (d := d) (y := x) (π := π) ?_ (f i) (hf i) (s i) rfl
      hc hc' (hp i) zero_le_one hC'
    intro v hv ht hb he
    rw [one_mul]
    apply le_trans _ (h v hv ht hb he).2
    apply pow_le_pow_left₀ (apply_nonneg _ _)
    rcases hx with rfl | rfl
    · exact le_max_left _ _
    exact le_max_right _ _
  refine ⟨hd' i, max_le (small y (Or.inl rfl)) (small t (Or.inr rfl)),
    fun v hv ht hb he ↦ ?_⟩
  have h' := h (v.comp (f i))
  rw [show ⇑(v.comp (f i)) = v ∘ (f i) from funext (MulRingSeminorm.comp_apply _ _)] at h'
  have h₁ := (h' (fun a b ↦ by
      simp only [Function.comp_apply, map_add]
      exact hv _ _) (ht.comp (hf i)) (fun b ↦ hb ⟨_, mem_powerBoundedSubring.mpr
        ((mem_powerBoundedSubring.mp b.property).map_of_isTateRing (hf i).continuousAt)⟩) he).1
  apply larger_on_shell hc hc' hC' ((apply_nonneg _ _).trans (le_max_left _ _)) h₁
  obtain ⟨b, hb', hu⟩ := annulus_factor P π d n i
  have e := congrArg v hb'
  rw [map_mul, map_pow, he] at e
  exact e.ge.trans (mul_le_of_le_one_right (apply_nonneg _ _)
    (hb ⟨_, mem_powerBoundedSubring.mpr hu⟩))

end ScottishTwenty.Shell.Regions
end
