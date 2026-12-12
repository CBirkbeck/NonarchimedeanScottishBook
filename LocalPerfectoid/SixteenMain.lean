module

public import LocalPerfectoid.SixteenArrow
public import LocalPerfectoid.SixteenGluing

@[expose] public section
open Set Topology OnePoint

namespace ScottishSixteen
universe u v

noncomputable section
attribute [local instance] t2_A t2_P

variable {V : Type u} [TopologicalSpace V] [CompactSpace V]
  {L : Type v} [TopologicalSpace L] [LocallyCompactSpace L] (f : V → A)

/-!
# Problem 16. The obstruction to a universal quotient

Topological part of the counterexample. A hypothetical quotient admitting
a perfectoid atlas would induce the lifts below after taking a compact
cover V of A. No locally compact arrow space L receiving those lifts
admits compatible maps to every one of the explicit test relations.

This file proves the obstruction in ordinary topology. It does not
formalize diamonds or the reduction from diamonds to these spaces.
-/

/-- Pairs of lifts of the same point. -/
abbrev Diagonal := {p : V × V // f p.1 = f p.2}

/-- Pairs of lifts of a point of row n and its translate. We retain the
coordinate in P to make its projection explicit. -/
abbrev RowPairs (n : ℕ) :=
  {p : (V × V) × P // f p.1.1 = row n p.2 ∧ f p.1.2 = row n (flipP p.2)}

theorem diagonal_compact (hf : Continuous f) : CompactSpace (Diagonal f) :=
  isCompact_iff_compactSpace.mp (isClosed_eq
    (hf.comp continuous_fst) (hf.comp continuous_snd)).isCompact

theorem rowPairs_compact (hf : Continuous f) (n : ℕ) : CompactSpace (RowPairs f n) := by
  exact isCompact_iff_compactSpace.mp ((isClosed_eq (hf.comp continuous_fst.fst)
      ((row_continuous n).comp continuous_snd)).inter
    (isClosed_eq (hf.comp continuous_fst.snd)
      (((row_continuous n).comp flipP.continuous).comp continuous_snd))).isCompact

omit [TopologicalSpace V] [CompactSpace V] in
theorem rowPairs_surjective (hs : Function.Surjective f) (n : ℕ) :
    Function.Surjective (fun x : RowPairs f n ↦ x.val.2) := by
  intro p
  obtain ⟨b,hb⟩ := hs (row n p)
  obtain ⟨c,hc⟩ := hs (row n (flipP p))
  exact ⟨⟨((b,c),p),hb,hc⟩,rfl⟩

omit [LocallyCompactSpace L] in
/-- The projection of the compact complement misses the fixed point
and therefore misses at least one of the approaching pairs. -/
theorem off_diagonal (hf : Continuous f) (hs : Function.Surjective f) (n : ℕ)
    (r : RowPairs f n → L) (hr : Continuous r)
    (N : Set L) (hN : ∀ x : RowPairs f n, x.val.2 = ∞ → r x ∈ interior N) :
    ∃ (m : ℕ) (b : Bool) (x : RowPairs f n), x.val.2 = OnePoint.some (m,b) ∧ r x ∈ N := by
  have := rowPairs_compact f hf n
  let C : Set P := (fun x : RowPairs f n ↦ x.val.2) '' (r ⁻¹' (interior N)ᶜ)
  have hc : IsClosed C :=
    (((isOpen_interior.isClosed_compl.preimage hr).isCompact).image
      continuous_subtypeVal.snd).isClosed
  have ho : (∞ : P) ∈ Cᶜ := by
    rintro ⟨x,hx,he⟩
    exact hx (hN x he)
  have hfin := isCompact_iff_finite.mp
    (((OnePoint.isOpen_iff_of_mem ho).mp hc.isOpen_compl).2)
  obtain ⟨⟨m,b⟩,hmb⟩ := hfin.exists_notMem
  have hout : OnePoint.some (m,b) ∉ C := fun h ↦ hmb fun h' ↦ h' h
  obtain ⟨x,hx⟩ := rowPairs_surjective f hs n (OnePoint.some (m,b))
  refine ⟨m,b,x,hx,interior_subset ?_⟩
  by_contra hh
  exact hout ⟨x,hh,hx⟩

/-- Even allowing arbitrary continuous comparison maps with the indicated
endpoints, no locally compact L works for every sequence of thresholds.
The theorem quantifies over every compact cover, not only V = A. -/
theorem no_common_comparison (hf : Continuous f) (hs : Function.Surjective f)
    (d : Diagonal f → L) (hd : Continuous d)
    (r : ∀ n, RowPairs f n → L) (hr : ∀ n, Continuous (r n))
    (hfixed : ∀ n (x : RowPairs f n), x.val.2 = ∞ → r n x ∈ range d) :
    ∃ k : ℕ → ℕ, ¬ ∃ c : L → Arrow k, Continuous c ∧
      ∀ n (x : RowPairs f n), endpoints (c (r n x)) =
        (f x.val.1.1, f x.val.1.2) := by
  have := diagonal_compact f hf
  obtain ⟨N,hN,hdN,-⟩ := exists_compact_between
    (isCompact_range hd) isOpen_univ (subset_univ _)
  choose m b x hx hxN using fun n ↦
    off_diagonal f hf hs n (r n) (hr n) N fun y hy ↦ hdN (hfixed n y hy)
  let k := fun n ↦ m n + 1
  refine ⟨k,?_⟩
  rintro ⟨c,hc,he⟩
  let g : L → ℕ := fun w ↦ (c w).val.2
  have hg : Continuous g := (continuous_subtypeVal.comp hc).snd
  have hfin := isCompact_iff_finite.mp (hN.image hg)
  apply (Set.infinite_range_of_injective Nat.succ_injective).not_finite
  apply hfin.subset
  rintro _ ⟨n,rfl⟩
  refine ⟨r n (x n),hxN n,?_⟩
  have hp : rel k (endpoints (c (r n (x n)))).1 (endpoints (c (r n (x n)))).2
      (g (r n (x n))) := (c (r n (x n))).property
  rw [he, (x n).property.1, (x n).property.2, hx] at hp
  exact rel_unique hp (Or.inr ⟨rfl,((index_atom k n (m n) (b n)).trans
    (ite_eq_left (Nat.lt_succ_self _))).symm⟩)

section Kernel

variable {Y : Type*} (q : X → Y)

/-- The set of arrows over an invariant map q after pulling back along
a cover of the first chart. We deliberately allow any locally compact
topology on this set. -/
def Kernel := {p : V × V // q (chart false (f p.1)) = q (chart false (f p.2))}

def kernelDiagonal (x : Diagonal f) : Kernel f q :=
  ⟨x.val,congrArg (fun a ↦ q (chart false a)) x.property⟩

def kernelRow (h : ∀ z, q (act z) = q z) (n : ℕ) (x : RowPairs f n) : Kernel f q :=
  ⟨x.val.1, by
    rw [x.property.1, x.property.2]
    exact invariant_agrees_on_rows q h n x.val.2⟩

/-- Topological obstruction for the explicit involution on X.
No choice of a locally compact topology on the kernel of an invariant
map can simultaneously make the canonical row and diagonal maps
continuous and admit continuous comparisons with every test relation. -/
theorem kernel_obstruction (hf : Continuous f) (hs : Function.Surjective f)
    (h : ∀ z, q (act z) = q z)
    [TopologicalSpace (Kernel f q)] [LocallyCompactSpace (Kernel f q)]
    (hd : Continuous (kernelDiagonal f q)) (hr : ∀ n, Continuous (kernelRow f q h n)) :
    ∃ k : ℕ → ℕ, ¬ ∃ c : Kernel f q → Arrow k, Continuous c ∧
      ∀ x, endpoints (c x) = (f x.val.1, f x.val.2) := by
  have hfixed (n : ℕ) (x : RowPairs f n) (hx : x.val.2 = ∞) :
      kernelRow f q h n x ∈ range (kernelDiagonal f q) := by
    have he : f x.val.1.1 = f x.val.1.2 := by
      rw [x.property.1, x.property.2, hx,flipP_infty]
    exact ⟨⟨x.val.1,he⟩,rfl⟩
  obtain ⟨k,hk⟩ := no_common_comparison f hf hs _ hd _ hr hfixed
  refine ⟨k,?_⟩
  rintro ⟨c,hc,he⟩
  exact hk ⟨c,hc,fun n x ↦ he (kernelRow f q h n x)⟩

end Kernel
end
end ScottishSixteen
