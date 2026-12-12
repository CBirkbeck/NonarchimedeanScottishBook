module
public import TauCeti.RingTheory.Huber.Normed
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Tactic.Ring

/-!
# A complete nonuniform Tate field for Problem 37

A sequence of continuous derivations on a valued field defines a subfield on
which their values tend to zero. The norm on this subfield is the maximum of
the original norm and the supremum of the norms of the derivative values.
-/

@[expose] public section

noncomputable section

namespace ScottishThirtySeven
open TauCeti.Huber Filter Topology
open scoped ZeroAtInfty

variable {K : Type} [NontriviallyNormedField K]

/-- Weighted continuous derivations, with a bounded sequence detecting
the growth of their operator norms. -/
structure Differential (K : Type) [NontriviallyNormedField K] where
  D : ℕ → K →+ K
  D_mul : ∀ i x y, D i (x * y) = x * D i y + y * D i x
  cont : ∀ i, Continuous (D i)
  v : ℕ → K
  v_le : ∀ i, ‖v i‖ ≤ 1
  v_lim : Tendsto v atTop (𝓝 0)
  D_off : ∀ i j, i ≠ j → D i (v j) = 0
  D_unbounded : ∀ C : ℝ, ∃ i, C < ‖D i (v i)‖

namespace Differential

variable (S : Differential K)

theorem D_one (i : ℕ) : S.D i 1 = 0 := by
  have h := S.D_mul i 1 1
  simp only [one_mul] at h
  exact (add_left_cancel (a := S.D i 1) (h.symm.trans (add_zero _).symm))

theorem D_inv (i : ℕ) {x : K} (hx : x ≠ 0) :
    S.D i x⁻¹ = -(x⁻¹ * (x⁻¹ * S.D i x)) := by
  have h := S.D_mul i x x⁻¹
  rw [mul_inv_cancel₀ hx, S.D_one] at h
  exact (eq_neg_of_add_eq_zero_left (show S.D i x⁻¹ + x⁻¹ * (x⁻¹ * S.D i x) = 0 from by
    simpa only [mul_add, inv_mul_cancel_left₀ hx, mul_zero] using
      congrArg (x⁻¹ * ·) h.symm))

def subfield : Subfield K where
  carrier := {x | Tendsto (fun i => S.D i x) atTop (𝓝 0)}
  zero_mem' := by simp
  one_mem' := by simp [D_one]
  add_mem' := by
    intro x y hx hy
    change Tendsto (fun i => S.D i x) atTop (𝓝 0) at hx
    change Tendsto (fun i => S.D i y) atTop (𝓝 0) at hy
    simpa using hx.add hy
  neg_mem' := by
    intro x hx
    change Tendsto (fun i => S.D i x) atTop (𝓝 0) at hx
    simpa using hx.neg
  mul_mem' := by
    intro x y hx hy
    change Tendsto (fun i => S.D i x) atTop (𝓝 0) at hx
    change Tendsto (fun i => S.D i y) atTop (𝓝 0) at hy
    simpa [S.D_mul] using (hy.const_mul x).add (hx.const_mul y)
  inv_mem' := by
    intro x hx
    change Tendsto (fun i => S.D i x) atTop (𝓝 0) at hx
    by_cases h : x = 0
    · simp [h]
    simpa [S.D_inv _ h] using ((hx.const_mul x⁻¹).const_mul x⁻¹).neg

/-- A type synonym to distinguish the graph topology from the subspace topology. -/
def A := ↥S.subfield

instance instField : Field S.A := inferInstanceAs (Field S.subfield)

def incl : S.A →+* K := S.subfield.subtype

theorem incl_inj : Function.Injective S.incl := by
  exact Subtype.val_injective

def values (x : S.A) : C₀(ℕ, K) :=
  ⟨⟨fun i => S.D i (S.incl x), continuous_of_discreteTopology⟩, by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    exact (show ↥S.subfield from x).property⟩

def graph : S.A →+ K × C₀(ℕ, K) :=
  AddMonoidHom.mk' (fun x => (S.incl x, S.values x)) fun x y => by
    refine Prod.ext (map_add S.incl _ _) (ZeroAtInftyContinuousMap.ext fun i => ?_)
    change S.D i (S.incl (x + y)) = S.D i (S.incl x) + S.D i (S.incl y)
    rw [map_add, map_add]

theorem graph_inj : Function.Injective S.graph := fun _ _ h =>
  S.incl_inj (congrArg Prod.fst h)

section Norm

local instance instGroup : NormedAddCommGroup S.A :=
  NormedAddCommGroup.induced _ _ S.graph S.graph_inj

theorem incl_le (x : S.A) : ‖S.incl x‖ ≤ ‖x‖ :=
  le_max_left _ ‖S.values x‖

theorem D_le (x : S.A) (i : ℕ) : ‖S.D i (S.incl x)‖ ≤ ‖x‖ :=
  ((S.values x).toBCF.norm_coe_le_norm i).trans (le_max_right ‖S.incl x‖ ‖S.values x‖)

theorem bound {x : S.A} {C : ℝ} (h : ‖S.incl x‖ ≤ C)
    (hd : ∀ i, ‖S.D i (S.incl x)‖ ≤ C) : ‖x‖ ≤ C :=
  max_le h (show ‖(S.values x).toBCF‖ ≤ C from
    BoundedContinuousFunction.norm_le_of_nonempty.mpr hd)

variable [IsUltrametricDist K]

instance instRing : NormedCommRing S.A where
  __ := S.instGroup
  __ := S.instField.toCommRing
  norm_mul_le x y := by
    apply S.bound
    · rw [map_mul, norm_mul]
      exact mul_le_mul (S.incl_le x) (S.incl_le y) (norm_nonneg _) (norm_nonneg _)
    intro i
    rw [map_mul, S.D_mul]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_mul, norm_mul]
    exact max_le (mul_le_mul (S.incl_le x) (S.D_le y i) (norm_nonneg _) (norm_nonneg _))
      ((mul_le_mul (S.incl_le y) (S.D_le x i) (norm_nonneg _) (norm_nonneg _)).trans_eq
        (mul_comm _ _))

end Norm

variable [IsUltrametricDist K]

instance instUltra : IsUltrametricDist S.A :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    apply S.bound
    · rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le_max (S.incl_le x) (S.incl_le y))
    intro i
    rw [map_add, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (S.D_le x i) (S.D_le y i))

instance instOne : NormOneClass S.A := by
  constructor
  apply le_antisymm
  · apply S.bound
    · simp
    · intro i
      simp [S.D_one]
  simpa using S.incl_le 1

theorem isometry_graph : Isometry S.graph :=
  isometry_iff_dist_eq.mpr fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    rfl

theorem incl_continuous : Continuous S.incl := S.isometry_graph.continuous.fst

omit [IsUltrametricDist K] in
theorem range_graph :
    Set.range S.graph = ⋂ i : ℕ, {p : K × C₀(ℕ, K) | S.D i p.1 = p.2 i} := by
  ext p
  simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩ i
    rfl
  intro h
  have hp : p.1 ∈ S.subfield := by
    change Tendsto (fun i => S.D i p.1) atTop (𝓝 0)
    simp_rw [h]
    simpa only [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using zero_at_infty p.2
  exact ⟨(show ↥S.subfield from ⟨p.1, hp⟩), Prod.ext rfl
    (ZeroAtInftyContinuousMap.ext h)⟩

instance instComplete [CompleteSpace K] : CompleteSpace S.A := by
  rw [completeSpace_iff_isComplete_range S.isometry_graph.isUniformInducing, S.range_graph]
  apply IsClosed.isComplete
  refine isClosed_iInter fun i => isClosed_eq ((S.cont i).comp continuous_fst) ?_
  exact (ZeroAtInftyContinuousMap.isometry_toBCF.continuous.comp
    continuous_snd).eval_const i

variable [CharP K 2]

instance instChar : CharP S.A 2 := (S.incl.charP_iff S.incl_inj 2).mpr inferInstance

omit [IsUltrametricDist K] in
theorem D_sq (x : K) (i : ℕ) : S.D i (x ^ 2) = 0 := by
  rw [sq, S.D_mul, ← two_mul, show (2 : K) = 0 from by
    simpa using CharP.cast_eq_zero K 2, zero_mul]

omit [IsUltrametricDist K] in
theorem sq_mem (x : K) : x ^ 2 ∈ S.subfield := by
  change Tendsto (fun i => S.D i (x ^ 2)) atTop (𝓝 0)
  simp [S.D_sq]

/-- The ordinary valued field injects into the graph field via Frobenius. -/
def square : K →+* S.A := (frobenius K 2).codRestrict S.subfield (S.sq_mem)

omit [IsUltrametricDist K] in
theorem incl_square (x : K) : S.incl (S.square x) = x ^ 2 := rfl

omit [IsUltrametricDist K] in
theorem square_incl (x : S.A) : S.square (S.incl x) = x ^ 2 :=
  S.incl_inj (by rw [incl_square, map_pow])

theorem norm_square (x : K) : ‖S.square x‖ = ‖x‖ ^ 2 := by
  apply le_antisymm
  · apply S.bound
    · rw [incl_square, norm_pow]
    · intro i
      rw [incl_square, S.D_sq, norm_zero]
      exact sq_nonneg _
  simpa only [incl_square, norm_pow] using S.incl_le (S.square x)

instance instTate : IsTateRing S.A := by
  obtain ⟨π, hπ, hπ'⟩ := NormedField.exists_norm_lt_one K
  apply IsTateRing.of_isUnit_norm_lt_one
    ((isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hπ)).map S.square)
  rw [S.norm_square]
  exact pow_lt_one₀ hπ.le hπ' (by decide)

end Differential

/-- Weight a family of partial derivatives by successive inverse powers of
π². The values on π^j u_j grow like π^(-j), while π^j u_j tends to zero. -/
def weighted (π : K) (u : ℕ → K) (d : ℕ → K →+ K)
    (hπ : 0 < ‖π‖ ∧ ‖π‖ < 1) (hdπ : ∀ i, d i π = 0) (hu : ∀ i, ‖u i‖ = 1)
    (hm : ∀ i x y, d i (x*y) = x*d i y + y*d i x)
    (hc : ∀ i, Continuous (d i)) (hd : ∀ i j, d i (u j) = if i = j then 1 else 0) :
    Differential K := by
  have hp (i j : ℕ) : d i (π ^ j) = 0 := by
    induction j with
    | zero =>
      have h := hm i 1 1
      simp only [one_mul] at h
      rw [pow_zero]
      exact (add_left_cancel (a := d i 1) (h.symm.trans (add_zero _).symm))
    | succ j ih => rw [pow_succ, hm, ih, hdπ, mul_zero, mul_zero, zero_add]
  refine
    { D := fun i => (AddMonoidHom.mulLeft (π⁻¹ ^ i * π⁻¹ ^ i)).comp (d i)
      D_mul := ?_
      cont := ?_
      v := fun j => π ^ j * u j
      v_le := ?_
      v_lim := ?_
      D_off := ?_
      D_unbounded := ?_ }
  · intro i x y
    change _ * d i (x * y) = x * (_ * d i y) + y * (_ * d i x)
    rw [hm]
    ring
  · intro i
    exact continuous_const.mul (hc i)
  · intro i
    rw [norm_mul, norm_pow, hu, mul_one]
    exact pow_le_one₀ (norm_nonneg _) hπ.2.le
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_mul, norm_pow, hu, mul_one]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hπ.2
  · intro i j hij
    change _ * d i (π ^ j * u j) = 0
    rw [hm, hd, ite_eq_right hij, hp, mul_zero, mul_zero, zero_add, mul_zero]
  · intro C
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt C ((one_lt_inv₀ hπ.1).mpr hπ.2)
    refine ⟨i, ?_⟩
    change C < ‖(π⁻¹ ^ i * π⁻¹ ^ i) * d i (π ^ i * u i)‖
    rw [hm, hd, ite_eq_left rfl, hp, mul_zero, add_zero, mul_one, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (norm_pos_iff.mp hπ.1), one_pow, mul_one, norm_pow, norm_inv]
    exact hi

end ScottishThirtySeven
