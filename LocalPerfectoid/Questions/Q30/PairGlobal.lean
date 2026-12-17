module

public import LocalPerfectoid.Questions.Q30.PairDifference

/-!
# Global approximation at the cut

For density the size of the lift on the full interval is immaterial.
Use the correction rule for Laurent exponent zero, then multiply by
the actual Laurent monomial. This preserves the relative error.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range.PairedLift
open Annulus Annulus.Paired Correction Radii Disc
variable {F : Type} [Field F] {t : ℝ} (S : Shifts t)

theorem res_monomial (ha : a ≤ t) (hb : t ≤ b) (e : Exp) :
    (restrict ha le_rfl hb (monomial (F := F) a b e)).val =
      C (term e 1 : Fibre F t) :=
  (rawRes_C ha hb _).trans (congrArg C (ev_term ha hb e 1))

theorem fixed_term (x : Piece F t t) (hx : x ∈ fixed F t)
    (y : Piece F t t) (e : Exp) (hy : y.val = C (term e 1)) :
    y * x ∈ fixed F t := by
  intro i hi n
  rw [Subring.coe_mul, hy, entry_C_mul, rootOp_rule, rootOp_mono, hx i hi, mul_zero, mul_zero,
    add_zero]

theorem translate (ha : a ≤ t) (hb : t ≤ b)
    (z : Residue F) (E : Finset ℕ) (f : ℕ → Word) (d m : ℤ) :
    ‖C (raw (t := t) z E f d m) - C (term (d, m) 1) *
      rawRes ha le_rfl hb (packet S f 0 z E 0 a b)‖ ≤ rate S F * Real.exp (t * m - d) := by
  have he : raw (t := t) z E f d m =
      term (d, m) 1 * raw (t := t) z E f 0 0 := by
    rw [raw, raw, term_mul, one_mul, show (d, m) + ((0, 0) : Exp) = (d, m) from add_zero _]
  have h₁ : ‖C (term (d, m) 1 : Fibre F t)‖ ≤ Real.exp (t * m - d) := by
    rw [norm_C, ← power_eq]
    exact gauss _ _
  have h₂ := full_error S f 0 z E 0 ha hb
  simp only [Int.cast_zero, mul_zero, sub_zero, Real.exp_zero, mul_one] at h₂
  rw [he, map_mul, ← mul_sub, mul_comm (rate S F)]
  exact norm_mul_le_of_le h₁ h₂

def globalFixed (F : Type) [Field F] (ha : a ≤ t) (hb : t ≤ b) : AddSubgroup (Raw F t t) :=
  ((fixed F t).comap (restrict ha le_rfl hb).toAddMonoidHom).map
    ((chart F t t).subtype.comp (restrict ha le_rfl hb)).toAddMonoidHom

theorem global_shift (ha : a ≤ t) (hb : t ≤ b) :
    ∀ y ∈ globalFixed F ha hb, y * X ∈ globalFixed F ha hb := by
  rintro x ⟨z, hz, rfl⟩
  refine ⟨z * variableX F a b, ?_, ?_⟩
  · change restrict ha le_rfl hb (z * variableX F a b) ∈ fixed F t
    rw [map_mul, res_X]
    exact shift_fixed _ hz
  change (restrict ha le_rfl hb (z * variableX F a b)).val = (restrict ha le_rfl hb z).val * X
  rw [map_mul, res_X]
  rfl

variable [CharP F 2]

include S in
theorem global_term (ha : a ≤ t) (hb : t ≤ b)
    (x : Fibre F t) (hx : x ∈ terms F t) :
    ∃ y ∈ globalFixed F ha hb, ‖C x - y‖ ≤ rate S F * ‖x‖ := by
  by_cases h : x = 0
  · exact ⟨0, (globalFixed F ha hb).zero_mem, by simp [h]⟩
  obtain ⟨⟨d, m⟩, v, hv, rfl⟩ := hx
  obtain ⟨z, E, f, hz, rfl⟩ := hv
  let w : Piece F a b :=
    ⟨packet S f 0 z E 0 a b, packet_mem S f 0 z hz E 0 (by simp)⟩
  have hw : restrict ha le_rfl hb w ∈ fixed F t :=
    fun i hi n ↦ packet_free S f 0 z hz E 0 ha hb i hi n
  refine ⟨(restrict ha le_rfl hb (monomial a b (d, m) * w)).val,
    ⟨_, ?_, rfl⟩, ?_⟩
  · change restrict ha le_rfl hb (monomial a b (d, m) * w) ∈ fixed F t
    rw [map_mul]
    exact fixed_term _ hw _ _ (res_monomial ha hb _)
  rw [map_mul, Subring.coe_mul, res_monomial, norm_raw h]
  exact translate S ha hb z E f d m

theorem global_step [PerfectRing F 2] (ha : a ≤ t) (hb : t ≤ b)
    (x : Piece F t t) (hx : x ∈ fixed F t) :
    ∃ y : Piece F a b, restrict ha le_rfl hb y ∈ fixed F t ∧
      ‖x - restrict ha le_rfl hb y‖ ≤ rate S F * ‖x‖ := by
  have hs (z : Fibre F t) (hz : z ∈ terms F t) (hn : ‖z‖ ≤ ‖x‖) :
      ∃ y ∈ globalFixed F ha hb, ‖C z - y‖ ≤ rate S F * ‖x‖ := by
    obtain ⟨y, hy, he⟩ := global_term S ha hb z hz
    exact ⟨y, hy, he.trans (mul_le_mul_of_nonneg_left hn (rate_pos S F).le)⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, he⟩ := full_step S _ x hx hs (global_shift ha hb)
  exact ⟨y, hy, he⟩

end ScottishThirty.Deformation.Range.PairedLift
end
