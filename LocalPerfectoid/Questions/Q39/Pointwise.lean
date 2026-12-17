module

public import LocalPerfectoid.Questions.Q39.Further

/-! # From individual classes on varying charts to one list at level one -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts
open IsLocalization
variable {R α β : Type*} [CommRing R] {k m n : ℕ} (f : α → R)

variable [Finite α]

/-- A class becomes zero after some admissible product refinement. -/
def Vanishes (π : R) (x : H f k) : Prop :=
  ∃ (κ : Type) (_inst : Fintype κ) (_hne : Nonempty κ) (h : κ → R), Admissible h π ∧
    restrictClasses f h k x = 0

theorem collect {π : R} {ι : Type*} [Finite ι] (d : ι → ℕ) (x : ∀ i, H f (d i))
    (hx : ∀ i, Vanishes f π (x i)) :
    ∃ (κ : Type) (_inst : Fintype κ) (_hne : Nonempty κ) (h : κ → R), Admissible h π ∧
      ∀ i, restrictClasses f h (d i) (x i) = 0 := by
  classical
  let := Fintype.ofFinite ι
  suffices hs : ∀ s : Finset ι,
      ∃ (κ : Type) (_inst : Fintype κ) (_hne : Nonempty κ) (h : κ → R), Admissible h π ∧
        ∀ i ∈ s, restrictClasses f h (d i) (x i) = 0 by
    obtain ⟨κ, hκ, hne, h, hh, he⟩ := hs Finset.univ
    exact ⟨κ, hκ, hne, h, hh, fun i ↦ he i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ ↦ 1, ⟨0, ?_⟩, by simp⟩
    rw [pow_zero]
    exact Ideal.subset_span ⟨(), rfl⟩
  | insert a s _ ih =>
    obtain ⟨κ, hκ, hne, h, hh, he⟩ := ih
    obtain ⟨κa', hκa, hne', g, hg, hge⟩ := hx a
    refine ⟨κ × κa', inferInstance, inferInstance, combine h g,
      admissible_product h g hh hg, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact further_right f h g _ hge
    exact further_left f h g _ (he i hi)

/-- The class-by-class condition on the chart rings, without a bound on
the auxiliary list or the denominator of the primitive. -/
def PointTest (π w : R) (j : ℕ) :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] (g : ι → R), Admissible g π →
    ∀ (i : Fin j) (x : H g (i.val + 1)), Vanishes g π (w • x)

theorem one_implies_point {π w : R} {j : ℕ} (ht : OneTest π w j) : PointTest π w j := by
  intro ι _ _ g hg i x
  obtain ⟨a, rfl⟩ := (comparison_bijective g (i.val + 1)).2 x
  obtain ⟨m, z, rfl⟩ := Module.DirectLimit.exists_of a
  obtain ⟨κ, hκ, hne, h, hh, he⟩ := one_implies_chart ht g hg m
  refine ⟨κ, hκ, hne, h, hh, ?_⟩
  rw [comparison, Module.DirectLimit.lift_of, map_smul, he]

/-- A single auxiliary list for every class at a finite level, across the
entire requested range. Only the source level needs finite generation. -/
theorem point_implies_chart [TauCeti.IsCoherentRing R] {π w : R} {j : ℕ}
    (ht : PointTest π w j) : ChartTest π w j := by
  intro ι _ _ g hg m
  let E (i : Fin j) := Level g (i.val + 1) m
  have gen (i : Fin j) : ∃ s : Finset (E i), Submodule.span R (s : Set (E i)) = ⊤ := by
    have := level_coherent g (i.val + 1) m
    exact Module.Finite.fg_top
  choose s hs using gen
  let T := Σ i : Fin j, ↥(s i)
  let d (t : T) := t.1.val + 1
  let x (t : T) : H g (d t) := w • realizeClass g (d t) m t.2.val
  obtain ⟨κ, hκ, hne, h, hh, he⟩ := collect g d x (π := π) (fun t ↦ ht g hg t.1 _)
  refine ⟨κ, hκ, hne, h, hh, fun i ↦ ?_⟩
  let u := w • (restrictClasses g h (i.val + 1)).comp (realizeClass g (i.val + 1) m)
  have hi : Submodule.span R (s i : Set (E i)) ≤ LinearMap.ker u := by
    apply Submodule.span_le.mpr
    intro a ha
    have e := he ⟨i, a, ha⟩
    unfold x at e
    rw [map_smul] at e
    exact LinearMap.mem_ker.mpr e
  rw [hs] at hi
  exact fun a ↦ LinearMap.mem_ker.mp (hi (Submodule.mem_top (x := a)))

theorem point_iff_one [TauCeti.IsCoherentRing R] (π w : R) (j : ℕ) :
    PointTest π w j ↔ OneTest π w j :=
  ⟨fun h ↦ (chart_iff_one ..).mp (point_implies_chart h), one_implies_point⟩

end ScottishThirtyNine.Charts
end
