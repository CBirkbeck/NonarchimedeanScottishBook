module
public import LocalPerfectoid.Questions.Q20.FlatUnion
public import Mathlib.Algebra.Algebra.Subalgebra.Directed
public import Mathlib.Algebra.Algebra.Subalgebra.Tower

/-! # Faithfully flat unions of tubes in a common algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.FlatAt

variable {R M A : Type} [CommRing R] [CommRing M] [CommRing A]
    [Algebra R M] [Algebra M A] [Algebra R A] [IsScalarTower R M A] {π : R}

/-- The ambient subalgebras may be taken over an intermediate ring. -/
theorem iSup (S : ℕ → Subalgebra M A) (hm : Monotone S)
    (hf : ∀ i, FlatAt π (S i)) : FlatAt π (↥(⨆ i, S i)) := by
  let u (i : ℕ) := (Subalgebra.inclusion (le_iSup S i)).restrictScalars R
  apply of_union u (fun _ _ _ h ↦ Subtype.ext (congrArg (fun y : ↥(⨆ j, S j) ↦ y.val) h)) _ hf
  intro α _ x
  let := Fintype.ofFinite α
  have hx (j : α) : ∃ i, (x j).val ∈ S i := by
    have h : (x j).val ∈ (↑(⨆ i, S i) : Set A) := (x j).property
    rwa [Subalgebra.coe_iSup_of_directed hm.directed_le, Set.mem_iUnion] at h
  choose k hk using hx
  let i := Finset.univ.sup k
  exact ⟨i, fun j ↦ ⟨⟨(x j).val, hm (show k j ≤ i from Finset.le_sup (Finset.mem_univ j))
    (hk j)⟩, rfl⟩⟩

end ScottishTwenty.Purity.FlatAt
end
