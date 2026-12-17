module

public import LocalPerfectoid.Questions.Q39.TupleEquiv

/-! # The bounded cohomology test on alternating arrays

The only input to the test is a commutative ring with a distinguished
element. In particular the statement of the test uses no topology,
valuations, or sheaf cohomology. Use denominator powers in the affine
chart rings, reducing the cochains before taking cohomology.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts

namespace Thick

variable {A : Type} [CommRing A] {α : Type} [Finite α]

def EventuallyZero (f : α → A) (π : A) (n : ℕ) {q : ℕ} (z : H f π n q) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (_ : Nonempty β) (h : β → A), Admissible h π ∧
    pullClasses f h π n q z = 0

/-- A test on the alternating arrays over A alone. -/
def ArrayTest (π : A) (N j : ℕ) : Prop :=
  ∀ {α : Type} [Fintype α] [Nonempty α] (f : α → A), Admissible f π →
    (∀ z : H f π (N + 1) 0, ∃ r : A, EventuallyZero f π (N + 1)
      (π ^ N • z - constant f π (N + 1) r)) ∧
    ∀ (k : Fin j) (z : H f π (N + 1) (k.val + 1)), EventuallyZero f π (N + 1) (π ^ N • z)

end Thick

namespace Center.Fibre.Tuple
open CategoryTheory TopologicalSpace TauCeti.Huber Inverse

variable {B : Type} [CommRing B] {R : Subring B} {π : R} {i : Model π}
    {α : Type} [Fintype α] [Nonempty α] {f : α → R} (hf : ideal f = i.I)
    [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    (hπ : IsPseudoUniformizer (π : B)) (ho : IsOpen (R : Set B))

private theorem addEquiv_sub {A D : Type*} [AddGroup A] [AddGroup D]
    (e : A ≃+ D) (x y : A) : e (x - y) = e x - e y := map_sub e x y

include hπ ho in
theorem test_iff_arrays (N j : ℕ) :
    Test π N j ↔ Thick.ArrayTest π N j := by
  have hn : N + 1 ≠ 0 := Nat.succ_ne_zero _
  constructor
  · rintro ⟨hz, hp⟩ α _ _ f ha
    let i := model f ha
    have hf : ideal f = i.I := rfl
    constructor
    · intro z
      obtain ⟨r, hr⟩ := hz i (equiv hf hπ ho hn 0 z)
      refine ⟨r, (dies_iff_pull hf hπ ho hn _).mp ?_⟩
      rw [addEquiv_sub (equiv hf hπ ho hn 0), equiv_smul, equiv_constant]
      exact hr
    intro k z
    refine (dies_iff_pull hf hπ ho hn _).mp ?_
    rw [equiv_smul]
    exact hp k i _
  intro h
  constructor
  · intro i z
    obtain ⟨α, ha, he, f, hf⟩ := generators i
    obtain ⟨x, rfl⟩ := (equiv hf hπ ho hn 0).surjective z
    obtain ⟨r, hr⟩ := (h f (by unfold Admissible; rw [hf]; exact i.adm)).1 x
    refine ⟨r, ?_⟩
    rw [← equiv_smul, ← equiv_constant hf hπ ho hn, ← addEquiv_sub (equiv hf hπ ho hn 0)]
    exact (dies_iff_pull hf hπ ho hn _).mpr hr
  intro k i z
  obtain ⟨α, ha, he, f, hf⟩ := generators i
  obtain ⟨x, rfl⟩ := (equiv hf hπ ho hn (k.val + 1)).surjective z
  rw [← equiv_smul]
  exact (dies_iff_pull hf hπ ho hn _).mpr ((h f (by unfold Admissible; rw [hf]; exact i.adm)).2 k x)

end Center.Fibre.Tuple

open TauCeti TauCeti.Huber Center.Fibre
open scoped Integral

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [CompleteSpace A] [T0Space A] [IsTateRing A]
  [IsStronglyNoetherian A] (S : Pair A) (P : PairOfDefinition A)
  (hP : P.ringOfDefinition ≤ S.plus) {π : S.plus}
  (hπ : IsPseudoUniformizer (π : A))

include hπ in
theorem power_iff_arrays (N j : ℕ) :
    (∀ k : Fin (j + 1), ∀ z : cohomology S P hP (k.val + 1), π ^ N • z = 0) ↔
      Thick.ArrayTest π N j := by
  have h := S.isRingOfIntegralElements
  exact (range_iff_test h.isPowerBounded_of_mem hP
    (Integral.sheaf P hP h.isPowerBounded_of_mem) hπ h.isOpen
    (fun _ hx ↦ Subring.isIntegrallyClosedIn_iff.mp h.isIntegrallyClosedIn hx) N j).trans
      (Tuple.test_iff_arrays hπ h.isOpen N j)

include hπ in
/-- A criterion in the abstract plus-ring, valid for every complete
Hausdorff strongly noetherian Tate pair. -/
theorem bounded_iff_arrays (j : ℕ) :
    (∀ k : Fin (j + 1), ∃ u : S.plus, IsPseudoUniformizer (u : A) ∧
      ∀ z : cohomology S P hP (k.val + 1), u • z = 0) ↔
      ∃ N : ℕ, Thick.ArrayTest π N j :=
  (Center.Fibre.bounded_iff S P hP hπ j).trans
    (exists_congr fun N ↦ Tuple.test_iff_arrays hπ S.isRingOfIntegralElements.isOpen N j)

end ScottishThirtyNine.Charts
end
