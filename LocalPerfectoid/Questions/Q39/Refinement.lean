module

public import LocalPerfectoid.Questions.Q39.Comparison

/-! # Naturality for the full product refinement -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts
open IsLocalization
variable {R α β : Type*} [CommRing R] {k m n : ℕ} (f : α → R)
variable (h : β → R) {r : ℕ}

theorem den_product (t : Fin k → α × β) :
    den (combine f h) t = den f (Prod.fst ∘ t) * den h (Prod.snd ∘ t) := by
  simp only [den, combine, Function.comp_apply, Finset.prod_mul_distrib]

def project (t : Fin k → α × β) :
    Loc f (Prod.fst ∘ t) →+* Loc (combine f h) t :=
  Away.lift _ (Away.isUnit_of_dvd (den (combine f h) t) (S := Loc (combine f h) t)
    (dvd_of_mul_right_eq _ (den_product f h t).symm))

theorem project_map (t : Fin k → α × β) (a : R) :
    project f h t (algebraMap R _ a) = algebraMap R _ a :=
  Away.lift_eq _ _ _

def restriction (k : ℕ) : Sections f k →ₗ[R] Sections (combine f h) k where
  toFun z t := project f h t (z (Prod.fst ∘ t))
  map_add' _ _ := by funext t; exact map_add _ _ _
  map_smul' _ _ := by
    funext t
    simp only [Pi.smul_apply, Algebra.smul_def, RingHom.id_apply, map_mul, project_map]

theorem restriction_fraction (hmr : m ≤ r) (x : Cochains R α k) :
    restriction f h k (fraction f m x) =
      fraction (combine f h) r (productPull f h m r k x) := by
  symm
  refine (eq_iff ..).mpr (fun t ↦ ?_)
  let A := algebraMap R (Loc (combine f h) t)
  have he := congrArg (project f h t) (spec f m x (Prod.fst ∘ t))
  rw [map_mul, map_pow, project_map, project_map] at he
  have hn : productPull f h m r k x t =
      (den f (Prod.fst ∘ t) ^ (r - m) * den h (Prod.snd ∘ t) ^ r) * x (Prod.fst ∘ t) := by
    simp only [productPull, pull_apply, Finset.prod_mul_distrib, Finset.prod_pow,
      den, Function.comp_apply]
  have hd : den (combine f h) t =
      den f (Prod.fst ∘ t) * den h (Prod.snd ∘ t) := den_product f h t
  have hp (a b : R) : (a * b) ^ r = a ^ (r - m) * b ^ r * a ^ m := by
    rw [mul_pow, mul_right_comm, ← pow_add, Nat.sub_add_cancel hmr]
  change A _ ^ r * project f h t _ = A _
  rw [hn, ← map_pow, congrArg (fun a ↦ A (a ^ r)) hd, hp, map_mul, map_pow, mul_assoc, he]
  simp only [A, map_mul]

variable [Finite α] [Finite β]

theorem restrict_closed (x : closed f k) :
    restriction f h k x.val ∈ closed (combine f h) k := by
  obtain ⟨m, y, hy, he⟩ := (cocycle_iff f x.val).mp
    ⟨x.property.1.1, x.property.1.2, x.property.2⟩
  rw [← he, restriction_fraction f h (le_refl m)]
  exact (realize (combine f h) k m (refineCycles f h (le_refl m) k ⟨y, hy⟩)).property

def restrictCycles (k : ℕ) : closed f k →ₗ[R] closed (combine f h) k :=
  ((restriction f h k).comp (closed f k).subtype).codRestrict _
    (fun x ↦ restrict_closed f h x)

def restrictClasses (k : ℕ) : H f k →ₗ[R] H (combine f h) k :=
  (LinearMap.range (coboundary f k)).mapQ (LinearMap.range (coboundary (combine f h) k))
    (restrictCycles f h (k + 1)) (by
      intro x hx
      obtain ⟨y, hy, ha, he⟩ := (boundary_mem f x).mp hx
      obtain ⟨m, z, hz, rfl⟩ := (alternating_iff f y).mp ⟨hy, ha⟩
      apply (boundary_mem _ _).mpr
      have ht := productPull_mem f h (le_refl m) hz
      refine ⟨_, regular_fraction _ ht.2, alternating_fraction _ _ ht.1, ?_⟩
      change _ = restriction f h _ x.val
      rw [← he, delta_fraction, delta_fraction, restriction_fraction f h (le_refl m)]
      exact congrArg (fraction (combine f h) m) (differential_productPull f h (le_refl m) z))

/-- The square with the two denominator maps commutes on cohomology. -/
theorem naturality (hmr : m ≤ r) (k : ℕ) (x : Level f k m) :
    restrictClasses f h k (realizeClass f k m x) =
      realizeClass (combine f h) k r (refineClasses f h hmr k x) := by
  obtain ⟨y, rfl⟩ := (LinearMap.range (boundaries f m k)).mkQ_surjective x
  simp only [Submodule.mkQ_apply, restrictClasses, realizeClass, refineClasses,
    Submodule.mapQ_apply]
  congr 1
  exact Subtype.ext (restriction_fraction f h hmr y.val)

omit [Finite α] [Finite β] in
theorem step_refine (hmr : m ≤ r) (k : ℕ) (x : Level f k m) :
    step (combine f h) k m r hmr (refineClasses f h (le_refl m) k x) =
      refineClasses f h hmr k x := by
  let g := combine f h
  obtain ⟨z, rfl⟩ := (LinearMap.range (boundaries f m k)).mkQ_surjective x
  simp only [Submodule.mkQ_apply, refineClasses, Submodule.mapQ_apply, step_mk]
  congr 1
  apply Subtype.ext
  change raiseBy g (r - m) _ (productPull f h m m _ z.val) = productPull f h m r _ z.val
  funext t
  rw [raise_apply, show den g t = _ from den_product f h t]
  simp only [productPull, pull_apply, Finset.prod_mul_distrib, Finset.prod_pow, den,
    Function.comp_apply, Nat.sub_self, pow_zero, one_mul, mul_pow]
  rw [← mul_assoc, mul_assoc _ _ (_ ^ m), ← pow_add, Nat.sub_add_cancel hmr]

omit [Finite α] [Finite β] in
theorem step_refine_trans {l : ℕ} (hr : m ≤ r) (hl : r ≤ l) (k : ℕ) (x : Level f k m) :
    step (combine f h) k r l hl (refineClasses f h hr k x) =
      refineClasses f h (hr.trans hl) k x := by
  rw [← step_refine _ _ hr, DirectedSystem.map_map' (step (combine f h) k), step_refine]

theorem point_iff (k m : ℕ) (x : Level f k m) :
    restrictClasses f h k (realizeClass f k m x) = 0 ↔
    ∃ r, ∃ hmr : m ≤ r, refineClasses f h hmr k x = 0 := by
  constructor
  · intro hz
    rw [naturality f h (le_refl m)] at hz
    have hzero : Module.DirectLimit.of R ℕ _ (step (combine f h) k) m
        (refineClasses f h (le_refl m) k x) = 0 := by
      apply (comparison_bijective (combine f h) k).1
      rw [comparison, Module.DirectLimit.lift_of, map_zero]
      exact hz
    obtain ⟨r, hmr, he⟩ := Module.DirectLimit.of.zero_exact hzero
    rw [step_refine] at he
    exact ⟨r, hmr, he⟩
  rintro ⟨r, hmr, he⟩
  rw [naturality f h hmr, he, map_zero]

/-- On a specified pair of covers, without any stabilization or finite
generation assumption, the exponent may depend on the individual class. -/
theorem annihilation_iff (w : R) (k : ℕ) :
    (∀ x, w • restrictClasses f h k x = 0) ↔
    ∀ (m : ℕ) (x : Level f k m), ∃ r, ∃ hmr : m ≤ r, w • refineClasses f h hmr k x = 0 := by
  constructor
  · intro ha m x
    simpa only [map_smul] using (point_iff f h k m (w • x)).mp
      (by rw [map_smul, map_smul, ha])
  intro ha y
  obtain ⟨a, rfl⟩ := (comparison_bijective f k).2 y
  obtain ⟨m, x, rfl⟩ := Module.DirectLimit.exists_of a
  obtain ⟨r, hmr, he⟩ := ha m x
  rw [comparison, Module.DirectLimit.lift_of, naturality f h hmr, ← map_smul, he, map_zero]

theorem uniform_at (w : R) (k m : ℕ) [Module.Finite R (Level f k m)]
    (ha : ∀ x, w • restrictClasses f h k (realizeClass f k m x) = 0) :
    ∃ r, ∃ hmr : m ≤ r, ∀ x, w • refineClasses f h hmr k x = 0 := by
  have pt (x : Level f k m) : ∃ r, ∃ hmr : m ≤ r, w • refineClasses f h hmr k x = 0 := by
    simpa only [map_smul] using (point_iff f h k m (w • x)).mp
      (by rw [map_smul, map_smul, ha])
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := Level f k m)
  choose r hr he using pt
  obtain ⟨a, ha⟩ := common (fun x : s ↦ r x.val)
  let l := max m a
  have ml : m ≤ l := le_max_left _ _
  refine ⟨l, ml, ?_⟩
  suffices hi : Submodule.span R (s : Set (Level f k m)) ≤
      LinearMap.ker (w • refineClasses f h ml k) by
    rw [hs] at hi
    exact fun x ↦ LinearMap.mem_ker.mp (hi (Submodule.mem_top (x := x)))
  apply Submodule.span_le.mpr
  intro x hx
  have hrl : r x ≤ l := (ha ⟨x, hx⟩).trans (le_max_right _ _)
  have H := congrArg (step (combine f h) k (r x) l hrl) (he x)
  rw [map_smul, map_zero, step_refine_trans] at H
  exact LinearMap.mem_ker.mpr H

/-- For finite source modules the denominator can be chosen uniformly on
each source level. The coefficient and both lists stay fixed. -/
theorem uniform_iff (w : R) (k : ℕ) [∀ i, Module.Finite R (Level f k i)] :
    (∀ x, w • restrictClasses f h k x = 0) ↔
    ∀ m, ∃ r, ∃ hmr : m ≤ r, ∀ x, w • refineClasses f h hmr k x = 0 := by
  constructor
  · intro ha m
    exact uniform_at f h w k m (fun _ ↦ ha _)
  intro ha
  apply (annihilation_iff ..).mpr
  intro m x
  obtain ⟨r, hr, hk⟩ := ha m
  exact ⟨r, hr, hk x⟩

end ScottishThirtyNine.Charts
end
