module

public import LocalPerfectoid.Questions.Q39.Equations

/-! # A denominator-one test for finite families over arbitrary commutative rings

A single auxiliary list suffices for any specified finite family of cycles,
including cycles in different degrees. The list can depend on the family.
This version makes no finiteness assumption on the modules of cycles.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts

variable {R α β : Type*} [CommRing R] {k m r N : ℕ}

/-- One auxiliary list for a given finite family of classes at level one. -/
def FiniteTest (π w : R) (j : ℕ) :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → R), Admissible g π →
    ∀ {T : Type} [Finite T] (i : T → Fin j) (x : ∀ a, Level g ((i a).val + 1) 1),
      ∃ (κ : Type) (_inst : Fintype κ) (_hne : Nonempty κ) (h : κ → R), Admissible h π ∧
        ∀ a, w • refineClasses g h (le_refl 1) ((i a).val + 1) (x a) = 0

/-- The array version of the test, with denominator one in both complexes. -/
def FiniteEquations (π w : R) (j : ℕ) :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → R), Admissible g π →
    ∀ {T : Type} [Finite T] (i : T → Fin j) (x : ∀ a, Cochains R ι ((i a).val + 2)),
      (∀ a, Entries g (x a)) → (∀ a, differential g _ (x a) = 0) →
      ∃ (κ : Type) (_inst : Fintype κ) (_hne : Nonempty κ) (h : κ → R), Admissible h π ∧
        ∀ a, ∃ y : Cochains R (ι × κ) ((i a).val + 1), Entries (combine g h) y ∧
          ∀ t, differential (combine g h) _ y t =
            w * ((∏ b, h (t b).2) * x a (Prod.fst ∘ t))

/-- Vanishing of one refined class, expressed on a fixed representative. -/
theorem refine_class_iff (w : R) (f : α → R) (h : β → R) (hr : m ≤ r)
    (x : cycles f m (k + 1)) :
    w • refineClasses f h hr k (Submodule.Quotient.mk x) = 0 ↔
      ∃ y ∈ terms (combine f h) r k,
        differential (fun p ↦ combine f h p ^ r) k y = w • productPull f h m r (k + 1) x.val := by
  unfold refineClasses
  rw [Submodule.mapQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨y, he⟩
    exact ⟨y.val, y.property, congrArg Subtype.val he⟩
  rintro ⟨y, hy, he⟩
  exact ⟨⟨y, hy⟩, Subtype.ext he⟩

/-- A primitive with any denominator for this class yields one at level
one on the same diagonal list that works for all classes with that bound. -/
theorem product_level_one_single [Fintype α] [Fintype β] (w : R) (f : α → R) (h : β → R)
    (hr : 1 ≤ r) (hm : r ≤ N) (hN : (r - 1) * Fintype.card (α × β) < N)
    (x : Level f (k + 1) 1) (hx : w • refineClasses f h hr (k + 1) x = 0) :
    w • refineClasses f (diagonal (combine f h) r N) (le_refl 1) (k + 1) x = 0 := by
  obtain ⟨z, rfl⟩ := (LinearMap.range (boundaries f 1 (k + 1))).mkQ_surjective x
  obtain ⟨y, hy, he⟩ := (refine_class_iff w f h hr z).mp hx
  apply (refine_class_iff ..).mpr
  simp only [pow_one]
  have hd : differential f _ z.val = 0 := by
    simpa only [pow_one] using LinearMap.mem_ker.mp z.property.2
  refine full_product f _ (fun a ↦ a.1.1) (ratio f h r N) (diagonal_ratio f h hr)
    (ratio_ideal f h hr hm hN).ge w z.property.1 hd (diagonalPull_mem _ hm hN hy) ?_
  have eq := diagonalPull_differential (combine f h) r N y
  simp only [pow_one] at eq
  rw [eq, he, map_smul, diagonal_composite]

/-- Read a primitive for the diagonal image of a single cycle back at
its original source level. -/
theorem recover_source_single [Fintype α] (w : R) (f : α → R) (h : β → R)
    (hm : m ≤ N) (hN : 1 ≤ N) (hc : (m - 1) * Fintype.card α < N)
    (x : cycles f m (k + 1))
    (hx : w • refineClasses (diagonal f m N) h (le_refl 1) k
      (Submodule.Quotient.mk ⟨_, diagonalPull_cycles f hm hc x.property⟩) = 0) :
    w • refineClasses f h hm k (Submodule.Quotient.mk x) = 0 := by
  obtain ⟨y, hy, he⟩ := (refine_class_iff ..).mp hx
  apply (refine_class_iff ..).mpr
  refine ⟨_, repeat_mem f h hm hN hc hy, ?_⟩
  unfold repeatPull
  rw [differential_pull (repeatIndex m N) (fun p ↦ h p.2 ^ (N - 1))
    (fun t ↦ combine (diagonal f m N) h t ^ 1) (fun p ↦ combine f h p ^ N)
    (repeat_weight f h hm hN), he, map_smul]
  exact congrArg (w • ·) (repeat_composite f h hm hN x.val)

theorem point_implies_finite {π w : R} {j : ℕ} (ht : PointTest π w j) :
    FiniteTest π w j := by
  intro ι _ _ g hg T _ i x
  let d (a : T) := (i a).val + 1
  let z (a : T) := w • realizeClass g (d a) 1 (x a)
  obtain ⟨κ, hκ, hne, h, hh, he⟩ := collect g d z (π := π) (fun a ↦ ht g hg (i a) _)
  have lev (a : T) : ∃ r, ∃ hr : 1 ≤ r, w • refineClasses g h hr (d a) (x a) = 0 := by
    simpa only [map_smul] using (point_iff g h (d a) 1 (w • x a)).mp
      (by rw [map_smul]; exact he a)
  choose r hr he' using lev
  obtain ⟨s, hs⟩ := common r
  let l := max 1 s
  have hl : 1 ≤ l := le_max_left _ _
  let N := l + (l - 1) * Fintype.card (ι × κ) + 1
  have hN : l ≤ N := by unfold N; omega
  have hc : (l - 1) * Fintype.card (ι × κ) < N := by unfold N; omega
  let F := combine g h
  refine ⟨_, inferInstance, inferInstance, diagonal F l N,
    admissible_diagonal F (admissible_product g h hg hh) hN hc, fun a ↦ ?_⟩
  apply product_level_one_single w g h hl hN hc
  have har : r a ≤ l := (hs a).trans (le_max_right _ _)
  have e := congrArg (step F (d a) (r a) l har) (he' a)
  rw [map_smul, map_zero, step_refine_trans] at e
  exact e

/-- The reverse implication only uses singleton families. -/
theorem point_of_single {π w : R} {j : ℕ}
    (ht : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → R), Admissible g π →
      ∀ (i : Fin j) (x : Level g (i.val + 1) 1),
        ∃ (κ : Type) (_inst : Fintype κ) (_hne : Nonempty κ) (h : κ → R), Admissible h π ∧
          w • refineClasses g h (le_refl 1) (i.val + 1) x = 0) :
    PointTest π w j := by
  intro ι _ _ g hg i x
  obtain ⟨a, rfl⟩ := (comparison_bijective g (i.val + 1)).2 x
  obtain ⟨m, z, rfl⟩ := Module.DirectLimit.exists_of a
  obtain ⟨y, rfl⟩ := (LinearMap.range (boundaries g m (i.val + 1))).mkQ_surjective z
  let N := m + (m - 1) * Fintype.card ι + 1
  have hm : m ≤ N := by unfold N; omega
  have hc : (m - 1) * Fintype.card ι < N := by unfold N; omega
  obtain ⟨κ, hκ, hne, h, hh, he⟩ := ht _ (admissible_diagonal g hg hm hc) i
    (Submodule.Quotient.mk ⟨_, diagonalPull_cycles g hm hc y.property⟩)
  have hy := recover_source_single w g h hm (by unfold N; omega) hc y he
  refine ⟨κ, hκ, hne, h, hh, ?_⟩
  rw [comparison, Module.DirectLimit.lift_of, map_smul, naturality g h hm,
    ← map_smul, Submodule.mkQ_apply, hy, map_zero]

theorem point_iff_finite (π w : R) (j : ℕ) : PointTest π w j ↔ FiniteTest π w j := by
  refine ⟨point_implies_finite, fun ht ↦ point_of_single ?_⟩
  intro ι _ _ g hg i x
  obtain ⟨κ, hκ, hne, h, hh, he⟩ := ht g hg (fun _ : Unit ↦ i) (fun _ ↦ x)
  exact ⟨κ, hκ, hne, h, hh, he ()⟩

theorem finite_equations_iff (π w : R) (j : ℕ) : FiniteEquations π w j ↔ FiniteTest π w j := by
  constructor
  · intro ht ι _ _ g hg T _ i x
    choose z hz using fun a ↦
      (LinearMap.range (boundaries g 1 ((i a).val + 1))).mkQ_surjective (x a)
    obtain ⟨κ, hκ, hne, h, hh, he⟩ := ht g hg i (fun a ↦ (z a).val)
      (fun a ↦ (entries_iff g _).mp (z a).property.1)
      (fun a ↦ by simpa only [pow_one] using LinearMap.mem_ker.mp (z a).property.2)
    refine ⟨κ, hκ, hne, h, hh, fun a ↦ ?_⟩
    rw [← hz a, Submodule.mkQ_apply, refine_class_iff]
    obtain ⟨y, hy, he'⟩ := he a
    refine ⟨y, (entries_iff _ _).mpr hy, ?_⟩
    funext t
    simpa [productPull, pull_apply] using he' t
  intro ht ι _ _ g hg T _ i x hx hd
  let z (a : T) : cycles g 1 ((i a).val + 2) :=
    ⟨x a, (entries_iff g _).mpr (hx a), LinearMap.mem_ker.mpr
      (by simpa only [pow_one] using hd a)⟩
  obtain ⟨κ, hκ, hne, h, hh, he⟩ := ht g hg i (fun a ↦ Submodule.Quotient.mk (z a))
  refine ⟨κ, hκ, hne, h, hh, fun a ↦ ?_⟩
  obtain ⟨y, hy, he'⟩ := (refine_class_iff ..).mp (he a)
  refine ⟨y, (entries_iff _ _).mp hy, fun t ↦ ?_⟩
  simpa [z, productPull, pull_apply] using congrFun he' t

/-- A denominator-one criterion on finite arrays, over any commutative ring. -/
theorem point_iff_finite_equations (π w : R) (j : ℕ) :
    PointTest π w j ↔ FiniteEquations π w j := by
  rw [point_iff_finite, finite_equations_iff]

end ScottishThirtyNine.Charts
end
