module
public import LocalPerfectoid.Questions.Q30.Dense
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # The global constrained graph algebra of Problem 30
Each index has its own test ring. Equality of the two continuous maps on
each face is a closed condition. Injectivity of restriction lets us prove
all ring identities on the scalar component alone. -/

@[expose] public section
noncomputable section
namespace ScottishThirty.Graph
open Filter Topology ZeroAtInftyContinuousMap IsUltrametricDist
open scoped ZeroAtInfty
variable {R : Type} [NormedCommRing R] [IsUltrametricDist R]
local instance : TopologicalSpace (Finset ℕ) := ⊥
local instance : DiscreteTopology (Finset ℕ) := ⟨rfl⟩

abbrev Family (R : Type) [NormedCommRing R] := C₀(Finset ℕ, R)

omit [IsUltrametricDist R] in
theorem estimate (x : Family R) (s : Finset ℕ) : ‖x s‖ ≤ ‖x‖ := x.toBCF.norm_coe_le_norm s

omit [IsUltrametricDist R] in
theorem bound (x : Family R) {C : ℝ} (h : ∀ s, ‖x s‖ ≤ C) : ‖x‖ ≤ C :=
  (BoundedContinuousFunction.norm_le_of_nonempty (f := x.toBCF)).mpr h

omit [IsUltrametricDist R] in
theorem finite_large (x : Family R) {ε : ℝ} (he : 0 < ε) : {s | ¬ ‖x s‖ < ε}.Finite := by
  have h := Metric.tendsto_nhds.mp (zero_at_infty x) ε he
  simpa [cocompact_eq_cofinite, eventually_cofinite] using h

def conv (x y : Family R) : Family R where
  toFun s := ∑ t ∈ s.powerset, x t * y (s \ t)
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite, Metric.tendsto_nhds]
    intro ε he
    let δ := ε / 2 / (‖x‖ + ‖y‖ + 1)
    have hd : 0 < δ := by unfold δ; positivity
    have h := (finite_large x hd).prod (finite_large y hd)
    have h' := h.image (fun p ↦ p.1 ∪ p.2)
    rw [eventually_cofinite]
    apply h'.subset
    intro s hs
    by_contra ht
    apply hs
    rw [dist_zero_right]
    refine lt_of_le_of_lt (norm_sum_le_of_forall_le_of_nonneg (by positivity : 0 ≤ ε / 2) ?_)
      (half_lt_self he)
    intro t hts
    have hx : ‖x t‖ < δ ∨ ‖y (s \ t)‖ < δ := by
      by_contra! hn
      exact ht ⟨(t, s \ t), ⟨hn.1.not_gt, hn.2.not_gt⟩, Finset.union_sdiff_of_subset
        (Finset.mem_powerset.mp hts)⟩
    refine (norm_mul_le _ _).trans ?_
    have hδ : δ * (‖x‖ + ‖y‖ + 1) = ε / 2 := div_mul_cancel₀ _ (by positivity)
    rcases hx with hx | hy
    · refine le_trans ?_ hδ.le
      exact mul_le_mul hx.le ((estimate y _).trans (by linarith [norm_nonneg x]))
        (norm_nonneg _) hd.le
    rw [mul_comm]
    exact (mul_le_mul hy.le ((estimate x _).trans (by linarith [norm_nonneg y]))
      (norm_nonneg _) hd.le).trans hδ.le

theorem conv_bound (x y : Family R) : ‖conv x y‖ ≤ ‖x‖ * ‖y‖ := by
  apply bound
  intro s
  exact norm_sum_le_of_forall_le_of_nonneg (by positivity) (s := s.powerset)
    (f := fun t ↦ x t * y (s \ t)) (fun t _ ↦ (norm_mul_le _ _).trans
      (mul_le_mul (estimate x _) (estimate y _) (norm_nonneg _) (norm_nonneg _)))

/-- The restrictions and derivatives on the ordinary annulus. -/
structure Tests (R : Type) [NormedCommRing R] where
  S : ℕ → Type
  [ring : ∀ i, NormedCommRing (S i)]
  res : ∀ i, R →+* S i
  d : ∀ i, R →+ S i
  inj : ∀ i, Function.Injective (res i)
  cont : ∀ i, Continuous (res i)
  dc : ∀ i, Continuous (d i)
  rule : ∀ i x y, d i (x * y) = res i x * d i y + d i x * res i y

attribute [instance] Tests.ring
variable (G : Tests R)

def constraints : AddSubgroup (Family R) where
  carrier := {x | ∀ (i : ℕ) (s : Finset ℕ), i ∉ s → G.res i (x (insert i s)) = G.d i (x s)}
  zero_mem' := by intro i s _; change G.res i 0 = G.d i 0; simp
  add_mem' := by
    intro x y hx hy i s hi
    change G.res i (x _ + y _) = G.d i (x s + y s)
    rw [map_add, map_add, hx i s hi, hy i s hi]
  neg_mem' := by
    intro x hx i s hi
    change G.res i (-x _) = G.d i (-x s)
    rw [map_neg, map_neg, hx i s hi]

theorem closed : IsClosed (constraints G : Set (Family R)) := by
  have he (s : Finset ℕ) : Continuous (fun x : Family R ↦ x s) := by
    let ev : Family R →+ R := ⟨⟨fun x ↦ x s, rfl⟩, fun _ _ ↦ rfl⟩
    exact AddMonoidHomClass.continuous_of_bound ev 1 (fun x ↦ by rw [one_mul]; exact estimate x s)
  simp only [constraints, AddSubgroup.coe_set_mk, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦
    isClosed_eq ((G.cont i).comp (he _)) ((G.dc i).comp (he _))

theorem conv_mem (x y : constraints G) : conv x.val y.val ∈ constraints G := by
  intro i s hi
  change G.res i (∑ t ∈ (insert i s).powerset, x.val t * y.val (insert i s \ t)) =
    G.d i (∑ t ∈ s.powerset, x.val t * y.val (s \ t))
  rw [Finset.sum_powerset_insert hi, map_add, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro t ht
  have hit : i ∉ t := fun h ↦ hi (Finset.mem_powerset.mp ht h)
  have his : i ∉ s \ t := fun h ↦ hi (Finset.mem_sdiff.mp h).1
  have eq : insert i s \ insert i t = s \ t := by
    ext a
    by_cases ha : a = i
    · subst a; simp [hi]
    simp [ha]
  rw [Finset.insert_sdiff_of_notMem s hit, eq, map_mul, map_mul,
    y.property i _ his, x.property i _ hit, G.rule]

end ScottishThirty.Graph
end
