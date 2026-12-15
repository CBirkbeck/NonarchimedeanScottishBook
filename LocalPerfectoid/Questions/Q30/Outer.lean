module

public import LocalPerfectoid.Questions.Q30.Analytic
public import LocalPerfectoid.Questions.Q30.Packet

/-! # Realising rational inequalities on an outer annulus

Equality of norms at the irrational endpoint causes no loss. After
division by the denominator the residual class is a constant, and the
strict inequality for the difference spreads to a neighbourhood. -/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus

open Graph Radii TauCeti TauCeti.Huber IsUltrametricDist

variable {k ι : Type} [Field k] {l : ℝ}

/-- A finite family in the unit ball at the outer endpoint belongs to
the unit ball on a common outer subinterval. -/
theorem outer_ball (hl : l < b) (s : Finset ι) (z : ι → R k l b)
    (hs : ∀ i ∈ s, ‖ev hl.le le_rfl (z i)‖ ≤ 1) :
    ∃ d : ℝ, d < b ∧ ∀ {t : ℝ} (ht : l ≤ t) (htb : t ≤ b), d < t →
      ∀ i ∈ s, ‖res ht htb le_rfl (z i)‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨l, hl, by simp⟩
  | @insert i s _ ih =>
    rw [Finset.forall_mem_insert] at hs
    obtain ⟨d, hd, h⟩ := ih hs.2
    obtain ⟨u, hu⟩ := reduces_to_constant irrational_b hs.1
    have hz : ‖ev hl.le le_rfl (z i - c l b u)‖ < 1 := by
      rw [map_sub, show ev hl.le le_rfl (c l b u) = c b b u from ev_term _ _ 0 _]
      exact hu
    obtain ⟨d', e, hde, h'⟩ := norm_lt_near hl.le le_rfl _ hz
    refine ⟨max d d', max_lt hd hde.1, ?_⟩
    intro t ht htb hdt
    rw [Finset.forall_mem_insert]
    refine ⟨?_, h ht htb (max_lt_iff.mp hdt).1⟩
    have hz' := h' ht htb le_rfl (fun _ hv ↦
      ⟨(max_lt_iff.mp hdt).2.trans_le hv.1, hv.2.trans_lt hde.2⟩)
    rw [map_sub, show res ht htb le_rfl (c l b u) = c t b u from res_term _ _ _ 0 _] at hz'
    rw [← sub_add_cancel (res ht htb le_rfl (z i)) (c t b u)]
    exact (norm_add_le_max _ _).trans (max_le hz'.le (const_le u))

/-- Spread simultaneous rational inequalities in the ordinary annulus. -/
theorem outer_divide (g : R k a b) (s : Finset ι) (f : ι → R k a b)
    (hg : ev a_le_b le_rfl g ≠ 0)
    (hs : ∀ i ∈ s, ‖ev a_le_b le_rfl (f i)‖ ≤ ‖ev a_le_b le_rfl g‖) :
    ∃ (q : ℚ) (hl : a < (q : ℝ)) (hr : (q : ℝ) < b),
      IsUnit (res hl.le hr.le le_rfl g) ∧
        ∀ i ∈ s, ∃ y : R k q b,
          res hl.le hr.le le_rfl g * y = res hl.le hr.le le_rfl (f i) ∧ ‖y‖ ≤ 1 := by
  obtain ⟨d, e, hde, h⟩ := unit_near_irrational a_le_b le_rfl irrational_b
    (show g ≠ 0 by intro he; exact hg (by rw [he, map_zero]))
  obtain ⟨u, hu, hub⟩ := exists_between (max_lt ((a_lt_s 0).trans (s_lt_b 0)) hde.1)
  obtain ⟨hau, hdu⟩ := max_lt_iff.mp hu
  obtain ⟨w, hw⟩ := (h hau.le hub.le le_rfl
    (fun _ hv ↦ ⟨hdu.trans_le hv.1, hv.2.trans_lt hde.2⟩)).exists_right_inv
  let z (i : ι) := w * res hau.le hub.le le_rfl (f i)
  have hz (i : ι) : res hau.le hub.le le_rfl g * z i = res hau.le hub.le le_rfl (f i) := by
    unfold z
    rw [← mul_assoc, hw, one_mul]
  have hz' (i : ι) (hi : i ∈ s) : ‖ev hub.le le_rfl (z i)‖ ≤ 1 := by
    have he := congrArg (ev hub.le le_rfl) (hz i)
    rw [map_mul, ev_res, ev_res] at he
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hg)).mp
    rw [mul_one, ← norm_product irrational_b, he]
    exact hs i hi
  obtain ⟨d', hd', h'⟩ := outer_ball hub s z hz'
  obtain ⟨q, hq, hr⟩ := exists_rat_btwn (max_lt hub hd')
  obtain ⟨huq, hdq⟩ := max_lt_iff.mp hq
  refine ⟨q, hau.trans huq, hr, h _ _ _ (fun _ hv ↦
    ⟨(hdu.trans huq).trans_le hv.1, hv.2.trans_lt hde.2⟩), ?_⟩
  intro i hi
  refine ⟨_, ?_, h' huq.le hr.le hdq i hi⟩
  have he := congrArg (res huq.le hr.le le_rfl) (hz i)
  rw [map_mul, res_res, res_res] at he
  exact he


/-- All higher graph components vanish after Frobenius, so a bound on
the empty coefficient suffices for power boundedness. -/
theorem piece_power_bounded {F : Type} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {r : ℝ} {h : l ≤ r} {hl : l < b} (x : piece F h hl)
    (hx : ‖Ambient.coeff x.val ∅‖ ≤ 1) : IsPowerBounded x := by
  have : CharP (SectionRing F l r) p := section_char _ _ _
  have hp := (Fact.out : p.Prime).pos
  apply IsPowerBounded.of_pow hp.ne'
  apply IsPowerBounded.of_norm_le_one
  apply Ambient.norm_le (x ^ p).val
  intro J
  rw [Interval.coeff_pow p]
  split
  · exact (norm_pow_le' _ hp).trans (pow_le_one₀ (norm_nonneg _) hx)
  rw [norm_zero]
  exact zero_le_one

variable (F : Type) [Field F]
local instance fieldOuter : NontriviallyNormedField (Fibre F b) := field irrational_b

/-- Every rational datum at the outer Gauss point is realised by restriction
to a closed outer annulus with rational inner endpoint. -/
theorem outer_bounds (p : ℕ) [Fact p.Prime] [CharP F p] (g : A F) (s : Finset (A F))
    (hg : (inputs F).coordinates.ρ g ≠ 0)
    (hs : ∀ x ∈ s, ‖(inputs F).coordinates.ρ x‖ ≤ ‖(inputs F).coordinates.ρ g‖) :
    ∃ (q : ℚ) (hl : a < (q : ℝ)) (hr : (q : ℝ) < b)
      (hu : IsUnit (fromGlobal (F := F) hl.le hr.le le_rfl hr g)),
      ∀ x ∈ s, IsPowerBounded (fromGlobal (F := F) hl.le hr.le le_rfl hr x * ↑hu.unit⁻¹) := by
  obtain ⟨q, hl, hr, hu, h⟩ := outer_divide (atSet ∅ g) s (atSet ∅) hg hs
  have : CharP (SectionRing F q b) p := section_char _ _ _
  let φ := fromGlobal (F := F) hl.le hr.le le_rfl hr
  have hφ : IsUnit (φ g) := Interval.isUnit_of_coeff p _ hu
  refine ⟨q, hl, hr, hφ, ?_⟩
  intro x hx
  obtain ⟨y, hy, hy'⟩ := h x hx
  let z := φ x * ↑hφ.unit⁻¹
  have he : φ g * z = φ x := by
    unfold z
    rw [mul_left_comm, hφ.mul_val_inv, mul_one]
  apply piece_power_bounded p z
  have he' : Ambient.coeff z.val ∅ = y := by
    apply hu.mul_right_inj.mp
    rw [hy]
    change Ambient.coeff (φ g).val ∅ * Ambient.coeff z.val ∅ = Ambient.coeff (φ x).val ∅
    rw [← Interval.coeff_empty_mul, he]
  rw [he']
  exact hy'

end ScottishThirty.Annulus
end
