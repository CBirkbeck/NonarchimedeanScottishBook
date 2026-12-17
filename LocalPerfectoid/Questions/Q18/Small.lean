module

public import LocalPerfectoid.Questions.Q09.LaurentDescent
public import TauCeti.RingTheory.Patching.FiniteProjective
public import TauCeti.RingTheory.Huber.Matrix

/-! # Small corrections on a strict cut -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch

open TauCeti.Huber Topology Filter ScottishNine.Laurent
open scoped Pointwise

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [IsUniform B] [CompleteSpace B] [T2Space B]

omit [T2Space B] in
theorem small_sum {u : B} (hu : IsPseudoUniformizer u)
    (a : ℕ → B) (ha : ∀ m, a m ∈ powerBoundedSubring B) :
    ∃ b : B, IsTopologicallyNilpotent b ∧ HasSum (fun m ↦ u ^ (m + 1) * a m) b := by
  have hu' := hu.isTopologicallyNilpotent
  have hu'' : u ∈ powerBoundedSubring B := mem_powerBoundedSubring.mpr
    (IsPowerBounded.of_isTopologicallyNilpotent hu')
  have hs : Summable (fun m : ℕ ↦ u ^ m * a m) := by
    rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
    intro U hU
    obtain ⟨V, hV, h⟩ := isBounded_iff.mp
      (IsUniform.isBounded_powerBoundedSubring (A := B)) U hU
    have ht : Tendsto (fun m : ℕ ↦ u ^ m) atTop (𝓝 0) := hu'
    change {m : ℕ | u ^ m * a m ∈ U} ∈ atTop
    exact Filter.mem_of_superset (show {m : ℕ | u ^ m ∈ V} ∈ atTop from ht hV) fun m hm ↦
      h (Set.mul_mem_mul hm (ha m))
  have hc : IsClosed (powerBoundedSubring B : Set B) :=
    (powerBoundedSubring B).toAddSubgroup.isClosed_of_isOpen (isOpen_powerBoundedSubring _)
  have hx : (∑' m, u ^ m * a m) ∈ powerBoundedSubring B :=
    hc.mem_of_tendsto hs.hasSum (Eventually.of_forall fun s ↦
      Subring.sum_mem _ fun m _ ↦ mul_mem (pow_mem hu'' _) (ha m))
  refine ⟨u * ∑' m, u ^ m * a m, ?_, ?_⟩
  · rw [mul_comm]
    exact (mem_powerBoundedSubring.mp hx).isTopologicallyNilpotent_mul hu'
  · simpa only [pow_succ', mul_assoc] using hs.hasSum.mul_left u

variable {C : Type} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [IsUniform C] [CompleteSpace C] [T2Space C]
variable {D : Type} [CommRing D] [TopologicalSpace D] [IsTopologicalRing D]
    [IsTateRing D] [IsUniform D] [T2Space D]
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]

variable {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}

omit [IsUniformAddGroup B] [IsUniform B] [CompleteSpace B] [T2Space B]
  [IsUniformAddGroup C] [IsUniform C] [CompleteSpace C] [T2Space C]
  [T2Space D] [IsTopologicalRing A] [IsTateRing A] in
/-- A single denominator suffices to lift the entire unit ball of the overlap. -/
theorem lift_small (H : StrictCut l r p q) {w : D} (hw : IsPseudoUniformizer w) :
    ∃ N : ℕ, ∀ y ∈ powerBoundedSubring D, ∃ b ∈ powerBoundedSubring B,
      ∃ c ∈ powerBoundedSubring C, p b - q c = w ^ N * y := by
  have ho := H.open_diff.image_mem_nhds (x := (0 : B × C))
    (((isOpen_powerBoundedSubring B).prod (isOpen_powerBoundedSubring C)).mem_nhds
      ⟨zero_mem _, zero_mem _⟩)
  rw [show delta p q (0 : B × C) = 0 by simp [delta]] at ho
  let P := PairOfDefinition.ofIsPseudoUniformizer _ (isOpen_powerBoundedSubring _)
    IsUniform.isBounded_powerBoundedSubring hw (mem_powerBoundedSubring.mpr
      (IsPowerBounded.of_isTopologicallyNilpotent hw.isTopologicallyNilpotent))
  obtain ⟨N, -, hN⟩ := (hw.hasBasis_nhds_zero P).mem_iff.mp ho
  refine ⟨N, fun y hy ↦ ?_⟩
  have hy' : y ∈ P.ringOfDefinition := by
    simp only [P, PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition]
    exact hy
  obtain ⟨⟨b, c⟩, ⟨hb, hc⟩, he⟩ := hN (show w ^ N * y ∈ (w ^ N) • (P.ringOfDefinition : Set D)
    from ⟨y, hy', rfl⟩)
  exact ⟨b, hb, c, hc, he⟩

variable {ι : Type} [Fintype ι]

omit [T2Space B] [T2Space C] [IsUniform D] in
/-- Correct a near-identity transition one row at a time. Smallness is measured
entrywise, so the denominator bound is independent of the size of the matrix. -/
theorem correct_row (cp : Continuous p) (cq : Continuous q)
    {u : B} {v : C} {w : D} (hu : IsPseudoUniformizer u) (hv : IsPseudoUniformizer v)
    (pu : p u = w) (qv : q v = w) {N : ℕ}
    (lift : ∀ y ∈ powerBoundedSubring D, ∃ b ∈ powerBoundedSubring B,
      ∃ c ∈ powerBoundedSubring C, p b - q c = w ^ N * y)
    (E : ι → ι → D) (hE : ∀ i j, E i j ∈ powerBoundedSubring D) (i : ι) :
    ∃ b : ι → B, ∃ c : ι → C, (∀ j, IsTopologicallyNilpotent (b j)) ∧
      ∀ j, p (b j) - q (c j) + w ^ (N + 1) * ∑ k, q (c k) * E k j = w ^ (N + 1) * E i j := by
  choose a ha d hd had using fun y : powerBoundedSubring D ↦ lift y.val y.property
  let step (s : ι → powerBoundedSubring D) (j : ι) : powerBoundedSubring D :=
    ⟨-∑ k, q (d (s k)) * E k j, neg_mem (Subring.sum_mem _ fun k _ ↦
      mul_mem (mem_powerBoundedSubring.mpr
        ((mem_powerBoundedSubring.mp (hd (s k))).map_of_isTateRing cq.continuousAt)) (hE k j))⟩
  let s : ℕ → ι → powerBoundedSubring D :=
    Nat.rec (fun j ↦ ⟨E i j, hE i j⟩) (fun _ z ↦ step z)
  choose b hb Hb using fun j ↦ small_sum hu (fun m ↦ a (s m j)) (fun m ↦ ha (s m j))
  choose c _ Hc using fun j ↦ small_sum hv (fun m ↦ d (s m j)) (fun m ↦ hd (s m j))
  refine ⟨b, c, hb, fun j ↦ ?_⟩
  let T (m : ℕ) := p (u ^ (m + 1) * a (s m j)) - q (v ^ (m + 1) * d (s m j))
  have ht : HasSum T (p (b j) - q (c j)) := ((Hb j).map p cp).sub ((Hc j).map q cq)
  have ht' (m : ℕ) : T m = w ^ (m + 1) * (w ^ N * (s m j).val) := by
    simp only [T, map_mul, map_pow, pu, qv, ← mul_sub, had]
  have he : HasSum (fun m : ℕ ↦ ∑ k, q (v ^ (m + 1) * d (s m k)) * E k j)
      (∑ k, q (c k) * E k j) :=
    hasSum_sum (f := fun k m ↦ q (v ^ (m + 1) * d (s m k)) * E k j)
      (fun k _ ↦ ((Hc k).map q cq).mul_right (E k j))
  have ht'' := (hasSum_nat_add_iff' 1).mpr ht
  rw [Finset.sum_range_one, ht', pow_one, show (s 0 j).val = E i j from rfl,
    ← mul_assoc, ← pow_succ'] at ht''
  have haux : (fun m : ℕ ↦ T (m + 1)) =
      (fun m : ℕ ↦ w ^ (N + 1) * -(∑ k, q (v ^ (m + 1) * d (s m k)) * E k j)) := by
    funext m
    rw [ht', show (s (m + 1) j).val = -(∑ k, q (d (s m k)) * E k j) from rfl]
    simp only [map_mul, map_pow, qv, mul_neg, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [haux] at ht''
  have h := ht''.unique (he.neg.mul_left (w ^ (N + 1)))
  rw [mul_neg, sub_eq_iff_eq_add] at h
  rw [h]
  abel

end ScottishEighteen.Patch
end
