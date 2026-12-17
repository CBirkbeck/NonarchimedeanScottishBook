module

public import LocalPerfectoid.Questions.Q30.PairOperators
public import LocalPerfectoid.Questions.Q30.RangeChart

/-!
# Paired corrections in the uniform interval charts

A corrected factor is a linear polynomial in X with coefficient vᵢb.
The identity δᵢ b = 0 is needed in degree two. Multiplicative closure
of the actual interval chart then handles a product of such factors.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range.PairedLift
open Annulus Annulus.Paired Correction Radii Disc

variable {F : Type} [Field F] {l r u t : ℝ}
    (S : Shifts t) (f : ℕ → Word) (m : ℤ)

def linear (F : Type) [Field F] (l r : ℝ) (i : ℕ) : Raw F l r :=
  let p := part S f m F l r i
  C p.1 + C (coord l r i * p.2) * X

theorem at_zero (i : ℕ) (hl : l ≤ u) (hr : u ≤ r) :
    atRadius hl hr (linear S f m F l r i) 0 = (part S f m F u u i).1 := by
  have h := congrArg Prod.fst (ev_pair (F := F) S f m hl hr i)
  simpa only [atRadius, linear, map_add, entry_C, entry_zero_mul_X, ite_true, add_zero,
    map_zero] using h

theorem at_one (i : ℕ) (hl : l ≤ u) (hr : u ≤ r) :
    atRadius hl hr (linear S f m F l r i) 1 =
      coord u u i * (part S f m F u u i).2 := by
  have h := congrArg Prod.snd (ev_pair (F := F) S f m hl hr i)
  change ev hl hr (part S f m F l r i).2 = (part S f m F u u i).2 at h
  simp [atRadius, linear, coord, h, ev_c]

theorem at_more (i n : ℕ) (hl : l ≤ u) (hr : u ≤ r) :
    atRadius hl hr (linear S f m F l r i) (n + 2) = 0 := by
  simp [atRadius, linear]

theorem linear_root (i j : ℕ) (hl : l ≤ u) (hr : u ≤ r) :
    rootOp u j (atRadius hl hr (linear S f m F l r i) 1) =
      if j = i then (part S f m F u u i).2 else 0 := by
  rw [at_one, rootOp_rule, (part_root S f m u i j).2, coord_root, mul_zero, zero_add]
  split <;> simp

theorem linear_low (i : ℕ) (hl : l ≤ u) (hr : u ≤ r) (n : ℕ) :
    Low (rootOp u) (n + 1) (atRadius hl hr (linear S f m F l r i) n) := by
  match n with
  | 0 =>
    rw [Low, at_zero]
    intro j
    rw [(part_root S f m u i j).1]
    exact low_zero _ _
  | 1 =>
    rw [Low]
    intro j
    rw [linear_root]
    split
    · rw [Low]
      intro k
      rw [(part_root S f m u i k).2]
      exact low_zero _ _
    · exact low_zero _ _
  | n + 2 =>
    rw [at_more]
    exact low_zero _ _

theorem linear_mem [CharP F 2] (i : ℕ) (hm : m < 0 → t ≤ l) :
    linear S f m F l r i ∈ chart F l r := by
  intro u hl hr
  have hu : m < 0 → t ≤ u := fun h ↦ (hm h).trans hl
  refine ⟨linear_low S f m i hl hr, ?_⟩
  intro j hj
  refine ⟨?_, ?_⟩
  · rw [at_zero]
    exact (part_root S f m u i j).1
  intro n
  match n with
  | 0 =>
    rw [linear_root, at_zero]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, part_rule _ _ _ _ hj hu]
    · rw [ite_eq_right (Ne.symm h), (part_other S f m i j hj h).1, mul_zero]
  | 1 =>
    rw [at_more _ _ _ _ 0, map_zero, at_one, δ_rule, coord_δ, mul_zero, add_zero]
    by_cases h : i = j
    · subst j
      rw [part_closed _ _ _ _ hj hu, mul_zero, mul_zero]
    · rw [(part_other S f m i j hj h).2, mul_zero, mul_zero]
  | n + 2 => rw [at_more _ _ _ _ (n + 1), at_more _ _ _ _ n, map_zero, map_zero, mul_zero]

theorem passive_mem (z : Residue F) (hz : Passive z) (e : Exp) :
    C (term e z) ∈ chart F l r := by
  intro u hl hr
  have he (n : ℕ) : atRadius hl hr (C (term e z)) n =
      if n = 0 then term e z else 0 := by
    simp only [atRadius, entry_C, apply_ite (ev hl hr), ev_term, map_zero]
  have hv (i n : ℕ) : rootOp u i (atRadius hl hr (C (term e z)) n) = 0 := by
    rw [he]
    split
    · rw [term_const, rootOp_rule, rootOp_const, hz.1, rootOp_mono, mul_zero, mul_zero, add_zero]
    exact map_zero _
  constructor
  · intro n
    rw [Low]
    intro i
    rw [hv]
    exact low_zero _ _
  intro i hi
  refine ⟨hv i 0, fun n ↦ ?_⟩
  rw [hv, he]
  split
  · rw [term_const e z, δ_rule, δ_const, hz.2, δ_mono, mul_zero, mul_zero, add_zero, mul_zero]
  rw [map_zero, mul_zero]

def packet (z : Residue F) (E : Finset ℕ) (d : ℤ) (l r : ℝ) : Raw F l r :=
  C (term (d, m) z) * ∏ i ∈ E, linear S f m F l r i

theorem packet_mem [CharP F 2] (z : Residue F) (hz : Passive z) (E : Finset ℕ)
    (d : ℤ) (hm : m < 0 → t ≤ l) :
    packet S f m z E d l r ∈ chart F l r :=
  (chart F l r).mul_mem (passive_mem z hz _) ((chart F l r).prod_mem
    fun i _ ↦ linear_mem S f m i hm)

end ScottishThirty.Deformation.Range.PairedLift
end
