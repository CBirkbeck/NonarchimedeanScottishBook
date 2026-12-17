module
public import LocalPerfectoid.Questions.Q09.LaurentDescent
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import TauCeti.RingTheory.Huber.UnitGroup

/-! # A matrix splitting lemma for a strict square of Tate rings -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Descent
open TauCeti.Huber Filter Topology ScottishNine.Laurent
open scoped Pointwise

private theorem uniform_pi {ι A : Type} [Finite ι] [TopologicalSpace A] [Zero A]
    {U : Set (ι → A)} (hU : U ∈ 𝓝 0) :
    ∃ W ∈ 𝓝 (0 : A), ∀ x : ι → A, (∀ i, x i ∈ W) → x ∈ U := by
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, _, t, ht, h⟩ := hU
  refine ⟨{a | ∀ i, a ∈ t i}, ?_, fun x hx ↦ h (fun i _ ↦ hx i i)⟩
  exact eventually_all.mpr ht

variable {B C D : Type}
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsTateRing B] [CompleteSpace B] [T2Space B]
  [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [IsTateRing C] [CompleteSpace C]
  [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D] [T2Space D]
  {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem matrix_units (ι B : Type) [Fintype ι] [DecidableEq ι]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] [CompleteSpace B] [T2Space B] :
    ∃ U : OpenAddSubgroup B, ∀ L : Matrix ι ι B, (∀ i j, L i j ∈ U) → IsUnit (1 + L) := by
  have h : {x : ι → ι → B | IsUnit (1 + Matrix.of x).det} ∈ 𝓝 0 := by
    have fc : Continuous (fun x : ι → ι → B ↦ (1 + Matrix.of x).det) :=
      (continuous_const.add (continuous_matrixOf.mpr continuous_id)).matrix_det
    apply (isOpen_setOf_isUnit.preimage fc).mem_nhds
    change IsUnit ((1 : Matrix ι ι B) + 0).det
    simp
  obtain ⟨V, hV, hV'⟩ := uniform_pi h
  obtain ⟨W, hW, hW'⟩ := uniform_pi hV
  obtain ⟨U, hU⟩ := NonarchimedeanAddGroup.is_nonarchimedean W hW
  refine ⟨U, fun L hL ↦ (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  exact hV' (fun i ↦ L i) fun i ↦ hW' _ fun j ↦ hU (hL i j)

private theorem weighted {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] {u : B}
    (hu : IsTopologicallyNilpotent u) {W : Set B} (hW : IsBounded W)
    (f : ℕ → B) (hf : ∀ n, f n ∈ W) :
    Summable (fun n : ℕ ↦ u ^ n * f n) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  exact hW.tendsto_mul hu (Eventually.of_forall hf)

private theorem weighted_mem {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] {u : B}
    (hu : IsTopologicallyNilpotent u) {W : Set B} (hW : IsBounded W)
    (f : ℕ → B) (hf : ∀ n, f n ∈ W)
    (U : OpenAddSubgroup B) (hU : ∀ n : ℕ, ∀ x ∈ W, u ^ n * x ∈ U) :
    ∑' n : ℕ, u ^ n * f n ∈ U := by
  apply U.isClosed.mem_of_tendsto (weighted hu hW f hf).hasSum.tendsto_sum_nat
  exact Eventually.of_forall fun n ↦ U.toAddSubgroup.sum_mem fun i _ ↦ hU i _ (hf i)

omit [T2Space B] [DecidableEq ι] in
private theorem solve {p : B →+* D} {q : C →+* D} (hp : Continuous p) (hq : Continuous q)
    {u : B} {v : C} (hu : IsPseudoUniformizer u) (hv : IsPseudoUniformizer v) (he : p u = q v)
    {U : OpenAddSubgroup B} {W : Set B} (hW : IsBounded W)
    (hw : ∀ n : ℕ, ∀ x ∈ W, u ^ n * x ∈ U)
    {Z : Set C} (hZ : IsBounded Z)
    (E : Matrix ι ι D)
    (L : ℕ → Matrix ι ι B) (R : ℕ → Matrix ι ι C)
    (hl : ∀ n i j, L n i j ∈ W) (hr : ∀ n i j, R n i j ∈ Z)
    (h0 : ∀ i j, p (L 0 i j) - q (R 0 i j) = E i j)
    (hs : ∀ n i j, q v * (p (L (n + 1) i j) - q (R (n + 1) i j)) =
        ∑ k, q (R n i k) * E k j) :
    ∃ A : Matrix ι ι B, ∃ H : Matrix ι ι C, (∀ i j, A i j ∈ U) ∧
      ∀ i j, p (A i j) - q (H i j) = E i j + ∑ k, q (H i k) * E k j := by
  let A := Matrix.of (fun i j ↦ ∑' n, u ^ n * L n i j)
  let H := Matrix.of (fun i j ↦ ∑' n, v ^ n * R n i j)
  refine ⟨A, H, fun i j ↦ weighted_mem hu.isTopologicallyNilpotent hW _
    (fun n ↦ hl n i j) U hw, fun i j ↦ ?_⟩
  have ha : HasSum (fun n ↦ p (u ^ n * L n i j)) (p (A i j)) :=
    (weighted hu.isTopologicallyNilpotent hW _ (fun n ↦ hl n i j)).hasSum.map p hp
  have hb (k) : HasSum (fun n ↦ q (v ^ n * R n i k)) (q (H i k)) :=
    (weighted hv.isTopologicallyNilpotent hZ _ (fun n ↦ hr n i k)).hasSum.map q hq
  have h₁ := (hasSum_nat_add_iff' 1).mpr (ha.sub (hb j))
  have h₂ : HasSum (fun n ↦ ∑ k, q (v ^ n * R n i k) * E k j)
      (∑ k, q (H i k) * E k j) := hasSum_sum fun k _ ↦ (hb k).mul_right _
  simp only [Finset.sum_range_one, pow_zero, one_mul, h0] at h₁
  have h₃ := h₁.congr_fun (g := fun n ↦ ∑ k, q (v ^ n * R n i k) * E k j) (by
    intro n
    simp only [map_mul, map_pow, he, pow_succ, mul_assoc, ← mul_sub, hs, Finset.mul_sum])
  exact sub_eq_iff_eq_add'.mp (h₃.unique h₂)

/-- An open scalar difference map suffices to solve the matrix equation
`1 + p(L) = (1 + q(R)) * (1 + E)` with left factor invertible, for
every sufficiently small `E`. There are no scalar-field hypotheses. -/
theorem matrix_split (ι : Type) [Fintype ι] [DecidableEq ι]
    {p : B →+* D} {q : C →+* D} (hp : Continuous p) (hq : Continuous q)
    (ho : IsOpenMap (delta p q))
    {u : B} {v : C} (hu : IsPseudoUniformizer u) (hv : IsPseudoUniformizer v) (he : p u = q v) :
    ∃ V ∈ 𝓝 (0 : D), ∀ E : Matrix ι ι D, (∀ i j, E i j ∈ V) →
      ∃ L : Matrix ι ι B, ∃ R : Matrix ι ι C, IsUnit (1 + L) ∧
        ∀ i j, p (L i j) - q (R i j) = E i j + ∑ k, q (R i k) * E k j := by
  obtain ⟨U, hU⟩ := matrix_units ι B
  obtain ⟨W₀, hW₀, hw₀⟩ := isBounded_iff.mp (isPowerBounded_iff.mp
    (IsPowerBounded.of_isTopologicallyNilpotent hu.isTopologicallyNilpotent)) _
      U.mem_nhds_zero
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := B)
  obtain ⟨Q⟩ := IsHuberRing.nonempty_pairOfDefinition (A := C)
  obtain ⟨S⟩ := IsHuberRing.nonempty_pairOfDefinition (A := D)
  let W : Set B := W₀ ∩ P.ringOfDefinition
  let Z : Set C := (Q.ringOfDefinition : Set C) ∩ q ⁻¹' S.ringOfDefinition
  have hw (n : ℕ) (x : B) (hx : x ∈ W) : u ^ n * x ∈ U := by
    rw [mul_comm]
    exact hw₀ (Set.mul_mem_mul hx.1 (Set.mem_range_self n))
  have hW : W ∈ 𝓝 (0 : B) :=
    inter_mem hW₀ (P.isOpen_ringOfDefinition.mem_nhds (Subring.zero_mem _))
  have hZ : Z ∈ 𝓝 (0 : C) := by
    apply inter_mem (Q.isOpen_ringOfDefinition.mem_nhds (Subring.zero_mem _))
    apply (S.isOpen_ringOfDefinition.preimage hq).mem_nhds
    simp
  have hd : delta p q '' (W ×ˢ Z) ∈ 𝓝 (0 : D) := by
    simpa only [delta, map_zero, Prod.fst_zero, Prod.snd_zero, sub_zero] using
      (ho.image_mem_nhds (x := (0, 0)) (prod_mem_nhds hW hZ))
  obtain ⟨T, hT⟩ := NonarchimedeanAddGroup.is_nonarchimedean _ hd
  let d := (hv.isUnit.map q).unit
  have hd' : ∀ a : D, q v * (↑d⁻¹ * a) = a := fun a ↦ by
    change (↑d : D) * (↑d⁻¹ * a) = a
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have hg : {a : D | ↑d⁻¹ * a ∈ T} ∈ 𝓝 0 := by
    apply (T.isOpen.preimage (continuous_const.mul continuous_id)).mem_nhds
    simp
  obtain ⟨V, hV, hv'⟩ := isBounded_iff.mp S.isBounded_ringOfDefinition _ hg
  refine ⟨V ∩ T, inter_mem hV T.mem_nhds_zero, fun E hE ↦ ?_⟩
  have hsplit (z : T) : ∃ l : B, ∃ r : C, l ∈ W ∧ r ∈ Z ∧ p l - q r = z.val := by
    obtain ⟨x, hx, hxx⟩ := hT z.property
    exact ⟨x.1, x.2, hx.1, hx.2, hxx⟩
  choose l r hl hr h using hsplit
  let M := ι → ι → T
  let step : M → M := fun m i j ↦
    ⟨↑d⁻¹ * ∑ k, q (r (m i k)) * E k j, by
      rw [Finset.mul_sum]
      refine T.toAddSubgroup.sum_mem fun k _ ↦ ?_
      rw [mul_comm (q _)]
      exact hv' (Set.mul_mem_mul (hE k j).1 (hr (m i k)).2)⟩
  let a : ℕ → M := fun n ↦ step^[n] fun i j ↦ ⟨E i j, (hE i j).2⟩
  obtain ⟨L, R, hl', he'⟩ := solve hp hq hu hv he
    (P.isBounded_ringOfDefinition.subset (show W ⊆ _ from Set.inter_subset_right)) hw
    (Q.isBounded_ringOfDefinition.subset (show Z ⊆ _ from Set.inter_subset_left)) E
    (fun n ↦ Matrix.of (fun i j ↦ l (a n i j)))
    (fun n ↦ Matrix.of (fun i j ↦ r (a n i j)))
    (fun n i j ↦ hl _) (fun n i j ↦ hr _) (fun i j ↦ h (a 0 i j)) (by
      intro n i j
      simp only [Matrix.of_apply, h]
      rw [show a (n + 1) = step (a n) from Function.iterate_succ_apply' ..]
      exact hd' _)
  exact ⟨L, R, hU L hl', he'⟩

end ScottishTwentyFive.Eventual.Descent
end
