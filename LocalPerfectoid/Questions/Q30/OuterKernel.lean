module

public import LocalPerfectoid.Questions.Q30.Analytic

/-!
# The nilpotent directions on an outer annulus

On a piece [l,b], the finitely many free singleton variables generate
the scalar kernel. In positive characteristic every element of this
kernel has zero p-th power.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus

open Graph Graph.Interval Radii

variable (F : Type) [Field F] {l u : ℝ} (hl : l < b)

/-- The exact singleton variable if it is free, extended by zero otherwise. -/
def outerEpsilon (i : ℕ) : piece F hl.le hl :=
  if hi : i ∈ free hl then
    epsilon (inner F hl.le) (free hl)
      ⟨{i}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi)⟩
  else 0

theorem coeff_outerEpsilon (i : ℕ) (hi : i ∈ free hl) (J : Finset ℕ) :
    Ambient.coeff (outerEpsilon F hl i).val J = if J = {i} then 1 else 0 := by
  rw [outerEpsilon, dite_eq_left hi, coeff_epsilon]

theorem outerEpsilon_empty (i : ℕ) :
    Ambient.coeff (outerEpsilon F hl i).val ∅ = 0 := by
  by_cases hi : i ∈ free hl
  · simp [coeff_outerEpsilon F hl i hi]
  rw [outerEpsilon, dite_eq_right hi]
  rfl

theorem outerEpsilon_sq (i : ℕ) : outerEpsilon F hl i ^ 2 = 0 := by
  by_cases hi : i ∈ free hl
  · rw [outerEpsilon, dite_eq_left hi, sq, mul_epsilon]
    simp
  simp [outerEpsilon, hi]

theorem restrict_outerEpsilon (hu : l ≤ u) (hb : u < b) (i : ℕ)
    (hi : i ∈ free (hu.trans_lt hb)) :
    restrict hu hb.le le_rfl hb (outerEpsilon F (hu.trans_lt hb) i) = outerEpsilon F hb i := by
  have hi' := (compatible (F := F) hu hb.le le_rfl hb).free hi
  apply Subtype.ext
  apply Ambient.ext
  intro J
  rw [restrict, Respects.coeff_restrict, coeff_outerEpsilon F _ i hi,
    coeff_outerEpsilon F _ i hi']
  split <;> simp

/-- Every element with zero scalar coefficient is a sum of multiples
of the free singleton variables. -/
theorem outerKernel_generated (x : piece F hl.le hl) (hx : Ambient.coeff x.val ∅ = 0) :
    ∃ w : ℕ → piece F hl.le hl, x = ∑ i ∈ free hl, outerEpsilon F hl i * w i := by
  let c (J : (free hl).powerset) :=
    embed (inner F hl.le) (free hl) (part x J (Finset.mem_powerset.mp J.property))
  have h (J : (free hl).powerset) : ∃ w : ℕ → piece F hl.le hl,
      epsilon (inner F hl.le) (free hl) J * c J =
        ∑ i ∈ free hl, outerEpsilon F hl i * w i := by
    have hJ := Finset.mem_powerset.mp J.property
    by_cases h0 : J.val = ∅
    · have he : J = emptyIndex (free hl) := Subtype.ext h0
      subst J
      have hz : part x ∅ (Finset.empty_subset _) = 0 := by
        apply (show Function.Injective (scalar (mute (inner F hl.le) (free hl))) from scalar_inj)
        rw [part_empty, hx, map_zero]
      have hc : c (emptyIndex (free hl)) = 0 := by
        change embed _ _ (part x ∅ _) = 0
        rw [hz, map_zero]
      exact ⟨fun _ ↦ 0, by simp [hc]⟩
    obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp h0
    let H : (free hl).powerset :=
      ⟨J.val.erase i, Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hJ)⟩
    let I : (free hl).powerset :=
      ⟨{i}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (hJ hi))⟩
    have hd : Disjoint I.val H.val := Finset.disjoint_singleton_left.mpr
      (Finset.notMem_erase i J.val)
    have he : joinIndex I H = J := by
      apply Subtype.ext
      change {i} ∪ J.val.erase i = J.val
      simp [hi]
    refine ⟨fun j ↦ if j = i then epsilon _ _ H * c J else 0, ?_⟩
    rw [Finset.sum_eq_single_of_mem i (hJ hi) (by intro k _ hki; simp [hki])]
    simp only [ite_true]
    rw [← mul_assoc, outerEpsilon, dite_eq_left (hJ hi)]
    change _ = epsilon (inner F hl.le) (free hl) I * epsilon _ _ H * c J
    rw [mul_epsilon, ite_eq_left hd, he]
  choose w hw using h
  refine ⟨fun i ↦ ∑ J, w J i, ?_⟩
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← hw]
  exact (expansion x).symm

theorem outerKernel_pow (p : ℕ) [Fact p.Prime] [CharP F p]
    (x : piece F hl.le hl) (hx : Ambient.coeff x.val ∅ = 0) : x ^ p = 0 := by
  have : CharP (SectionRing F l b) p := section_char _ _ p
  apply Subtype.ext
  apply Ambient.ext
  intro J
  change Ambient.coeff (x.val ^ p) J = 0
  rw [Ambient.coeff_pow p, hx, zero_pow (Fact.out : p.Prime).ne_zero, ite_self]

/-- The forgetful map on an outer piece. -/
def outerScalar : piece F hl.le hl →+* SectionRing F l b :=
  (scalar (mute (inner F hl.le) (free hl))).comp (retract _ _)

theorem outerScalar_apply (x : piece F hl.le hl) :
    outerScalar F hl x = Ambient.coeff x.val ∅ :=
  part_empty x

theorem outerKernel_eq :
    RingHom.ker (outerScalar F hl) = Ideal.span (outerEpsilon F hl '' (free hl : Set ℕ)) := by
  apply le_antisymm
  · intro x hx
    rw [RingHom.mem_ker, outerScalar_apply] at hx
    obtain ⟨w, rfl⟩ := outerKernel_generated F hl x hx
    exact Ideal.sum_mem _ fun i hi ↦ Ideal.mul_mem_right _ _
      (Ideal.subset_span ⟨i, hi, rfl⟩)
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, _, rfl⟩
    exact (outerScalar_apply F hl _).trans (outerEpsilon_empty F hl _)

/-- The scalar kernel on one outer piece is nilpotent, with a bound
depending on the number of free coordinates on that piece. -/
theorem outerKernel_nilpotent :
    RingHom.ker (outerScalar F hl) ^ ((free hl).card + 1) = 0 := by
  have h (J : Finset ℕ) : Ideal.span (outerEpsilon F hl '' (J : Set ℕ)) ^ (J.card + 1) = 0 := by
    induction J using Finset.induction_on with
    | empty => simp
    | @insert i J hi ih =>
      rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, ← Ideal.add_eq_sup,
        Finset.card_insert_of_notMem hi]
      have hs : Ideal.span {outerEpsilon F hl i} ^ 2 = 0 := by
        rw [Ideal.span_singleton_pow, outerEpsilon_sq, Ideal.zero_eq_bot]
        simp
      exact (Commute.all _ _).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero hs ih (by omega)
  rw [outerKernel_eq]
  exact h _

end ScottishThirty.Annulus
end
