module

public import LocalPerfectoid.Questions.Q39.TupleChart
public import LocalPerfectoid.Questions.Q39.PairTest

/-! # Cohomology of a thickening from alternating chart arrays -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Center.Fibre.Tuple

open CategoryTheory CategoryTheory.Limits TopologicalSpace TauCeti.Huber Inverse
open scoped Classical
variable {B : Type} [CommRing B] {R : Subring B} {π : R} {i j : Model π}
    {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    {f : α → R} {h : β → R} (hf : ideal f = i.I)

variable [TopologicalSpace B] [IsTopologicalRing B] (hπ : IsPseudoUniformizer (π : B))
    (ho : IsOpen (R : Set B)) {n : ℕ} (hn : n ≠ 0)

abbrev ordering (α : Type) [Fintype α] := (Fintype.equivFin α).linearOrder

def equiv (q : ℕ) : Thick.H f π n q ≃+ (additiveSheaf n i).H q :=
  letI := ordering α
  (iso hf n (bijective hf hπ ho hn)).sheafEquiv (cover hf hπ ho) (acyclic hf hπ ho hn) q

theorem equiv_smul (q : ℕ) (r : R) (z : Thick.H f π n q) :
    equiv hf hπ ho hn q (r • z) =
      Sheaf.H.map (multiply n i r) q (equiv hf hπ ho hn q z) :=
  letI := ordering α
  iso_smul hf n (bijective hf hπ ho hn) (cover hf hπ ho) (acyclic hf hπ ho hn) q r z

theorem equiv_constant (r : R) :
    equiv hf hπ ho hn 0 (Thick.constant f π n r) = constantClass n i r :=
  letI := ordering α
  iso_constant hf n (bijective hf hπ ho hn) (cover hf hπ ho) (acyclic hf hπ ho hn) r

variable [IsTateRing B]

theorem equiv_pull (hg : ideal (combine f h) = j.I) (e : j ≤ i) (q : ℕ) (z : Thick.H f π n q) :
    equiv hg hπ ho hn q (Thick.pullClasses f h π n q z) =
      whole _ (restrictMap n hπ ho e) q (equiv hf hπ ho hn q z) :=
  letI := ordering α
  letI := ordering (α × β)
  iso_restrict hf n hπ ho hg e (bijective hf hπ ho hn) (bijective hg hπ ho hn)
    (cover hf hπ ho) (cover hg hπ ho) (acyclic hf hπ ho hn) (acyclic hg hπ ho hn) q z

omit [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B] in
theorem generators (i : Model π) :
    ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (f : α → R), ideal f = i.I := by
  obtain ⟨k, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp i.fg
  let f : Option (Fin k) → R := fun a ↦ a.elim 0 s
  refine ⟨Option (Fin k), inferInstance, inferInstance, f, le_antisymm ?_ ?_⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨_ | a, rfl⟩
    · exact i.I.zero_mem
    rw [← hs]
    exact Submodule.subset_span (Set.mem_range_self a)
  rw [← hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  exact Ideal.subset_span ⟨some a, rfl⟩

def model (f : α → R) (ha : Admissible f π) : Model π :=
  ⟨ideal f, Submodule.fg_span (Set.finite_range f), ha⟩

omit [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B] in
omit [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] in
include hf in
theorem product_ideal {j : Model π} (hh : ideal h = j.I) :
    ideal (combine f h) = (i * j).I := by
  change _ = i.I * j.I
  rw [← hf, ← hh]
  exact span_combine f h

private theorem addEquiv_zero {A D : Type*} [AddMonoid A] [AddMonoid D] (e : A ≃+ D) :
    e 0 = 0 := map_zero e

theorem dies_iff_pull {q : ℕ} (z : Thick.H f π n q) :
    Dies n (equiv hf hπ ho hn q z) ↔
      ∃ (β : Type) (_ : Fintype β) (_ : Nonempty β) (h : β → R), Admissible h π ∧
        Thick.pullClasses f h π n q z = 0 := by
  rw [dies_iff n hπ ho]
  constructor
  · rintro ⟨l, ⟨k, rfl⟩, he⟩
    obtain ⟨β, hβ, hne, h, hh⟩ := generators k
    have hg := product_ideal hf hh
    refine ⟨β, hβ, hne,
      h, by unfold Admissible; rw [hh]; exact k.adm, (equiv hg hπ ho hn q).injective ?_⟩
    rw [equiv_pull hf hπ ho hn hg (Model.le_left i k), he, addEquiv_zero (equiv hg hπ ho hn q)]
  rintro ⟨β, hβ, hne, h, hh, he⟩
  let k := model h hh
  have hg := product_ideal hf (j := k) (h := h) rfl
  refine ⟨i * k, Model.le_left i k, ?_⟩
  rw [← equiv_pull hf hπ ho hn hg (Model.le_left i k), he, addEquiv_zero (equiv hg hπ ho hn q)]

end ScottishThirtyNine.Charts.Center.Fibre.Tuple
end
