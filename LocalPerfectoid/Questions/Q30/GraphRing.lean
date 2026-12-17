module
public import LocalPerfectoid.Questions.Q30.Graph
/-! # The Banach domain and the first-order coordinate lifts -/

@[expose] public section
noncomputable section
namespace ScottishThirty.Graph
open Filter Topology ZeroAtInftyContinuousMap IsUltrametricDist
open scoped ZeroAtInfty
variable {R : Type} [NormedCommRing R] [IsUltrametricDist R]
local instance : TopologicalSpace (Finset ℕ) := ⊥
local instance : DiscreteTopology (Finset ℕ) := ⟨rfl⟩
variable {G : Tests R}

/-- Null families satisfying every derivative constraint. -/
def RingOf (G : Tests R) := ↥(constraints G)

local instance group : NormedAddCommGroup (RingOf G) :=
  inferInstanceAs (NormedAddCommGroup ↥(constraints G))

def vec (x : RingOf G) := (x : ↥(constraints G)).val

def atSet (s : Finset ℕ) : RingOf G →+ R where
  toFun x := vec x s
  map_zero' := rfl
  map_add' _ _ := rfl

theorem test (x : RingOf G) (i : ℕ) (s : Finset ℕ) (hi : i ∉ s) :
    G.res i (atSet (insert i s) x) = G.d i (atSet s x) := x.property i s hi

theorem scalar_inj : Function.Injective (atSet (G := G) ∅) := by
  intro x y he
  apply Subtype.ext
  apply ZeroAtInftyContinuousMap.ext
  intro s
  change atSet s x = atSet s y
  induction s using Finset.induction_on with
  | empty => exact he
  | @insert i s hi ih =>
    apply G.inj i
    rw [test _ _ _ hi, test _ _ _ hi, ih]

def jet (i : ℕ) (a b : R) (ha : ∀ j, G.d j a = if j = i then G.res j b else 0)
    (hb : ∀ j, G.d j b = 0) : RingOf G := by
  let f : Family R :=
    { toFun := fun s ↦ if s = ∅ then a else if s = {i} then b else 0
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [cocompact_eq_cofinite]
        apply tendsto_const_nhds.congr'
        filter_upwards [Filter.eventually_cofinite_ne (∅ : Finset ℕ),
          Filter.eventually_cofinite_ne ({i} : Finset ℕ)] with s hs ht
        simp [hs, ht] }
  refine ⟨f, ?_⟩
  intro j s hj
  by_cases hs : s = ∅
  · subst s
    by_cases he : j = i
    · subst j; simp [f, ha]
    simp [f, ha, he]
  have ht : insert j s ≠ ({i} : Finset ℕ) := by
    intro h
    have hji : j = i := Finset.mem_singleton.mp (h ▸ Finset.mem_insert_self j s)
    subst j
    obtain ⟨k, hk⟩ := Finset.ne_empty_iff_nonempty.mp hs
    have hki : k = i := Finset.mem_singleton.mp (h ▸ Finset.mem_insert_of_mem hk)
    exact hj (hki ▸ hk)
  by_cases h : s = {i}
  · have hh : j ≠ i := by simpa [h] using hj
    simp [f, h, hb, hh]
  simp [f, ht, hs, h]

def pure (a : R) (ha : ∀ j, G.d j a = 0) : RingOf G :=
  jet 0 a 0 (by simp [ha]) (by simp)

omit [IsUltrametricDist R] in
theorem d_one (G : Tests R) (i : ℕ) : G.d i 1 = 0 := by
  have h := G.rule i 1 1
  simp only [map_one, mul_one, one_mul] at h
  exact add_left_cancel (show G.d i 1 + G.d i 1 = G.d i 1 + 0 by rw [← h, add_zero])

instance : One (RingOf G) := ⟨pure 1 (d_one G)⟩
instance : Mul (RingOf G) := ⟨fun x y ↦ ⟨_, conv_mem G x y⟩⟩

theorem base_mul (x y : RingOf G) : atSet ∅ (x * y) = atSet ∅ x * atSet ∅ y := by
  change ∑ t ∈ (∅ : Finset ℕ).powerset, vec x t * vec y (∅ \ t) = _
  simp
  rfl

instance ring : CommRing (RingOf G) where
  __ := (group (G := G)).toAddCommGroup
  mul_assoc x y z := scalar_inj (by simp only [base_mul, mul_assoc])
  one_mul x := scalar_inj (by rw [base_mul, show atSet ∅ (1 : RingOf G) = 1 from rfl, one_mul])
  mul_one x := scalar_inj (by rw [base_mul, show atSet ∅ (1 : RingOf G) = 1 from rfl, mul_one])
  left_distrib x y z := scalar_inj (by simp only [base_mul, map_add, mul_add])
  right_distrib x y z := scalar_inj (by simp only [base_mul, map_add, add_mul])
  mul_comm x y := scalar_inj (by rw [base_mul, base_mul, mul_comm])
  zero_mul x := scalar_inj (by rw [base_mul, map_zero, zero_mul])
  mul_zero x := scalar_inj (by rw [base_mul, map_zero, mul_zero])

instance normed : NormedCommRing (RingOf G) where
  __ := group
  __ := ring
  norm_mul_le x y := conv_bound (vec x) (vec y)

def scalar (G : Tests R) : RingOf G →+* R :=
  { atSet ∅ with map_one' := rfl, map_mul' := base_mul }

instance [IsDomain R] : IsDomain (RingOf G) := Function.Injective.isDomain (scalar G) scalar_inj

instance [CompleteSpace R] : CompleteSpace (RingOf G) := by
  have := closed G
  exact IsClosed.completeSpace_coe (s := (constraints G : Set (Family R)))

theorem at_le (s : Finset ℕ) (x : RingOf G) : ‖atSet s x‖ ≤ ‖x‖ := estimate (vec x) s

instance : IsUltrametricDist (RingOf G) :=
  isUltrametricDist_of_forall_norm_add_le_max_norm fun x y ↦ by
    apply bound (vec (x + y))
    intro s
    exact (norm_add_le_max _ _).trans (max_le_max (at_le s x) (at_le s y))

theorem pure_norm (a : R) (ha : ∀ j, G.d j a = 0) : ‖pure a ha‖ = ‖a‖ := by
  refine le_antisymm ?_ (show ‖a‖ ≤ ‖pure a ha‖ from at_le ∅ (pure a ha))
  apply bound (vec _)
  intro s
  by_cases h : s = ∅ <;> simp [vec, pure, jet, h]

instance [NormOneClass R] : NormOneClass (RingOf G) := ⟨(pure_norm _ (d_one G)).trans norm_one⟩

end ScottishThirty.Graph
end
