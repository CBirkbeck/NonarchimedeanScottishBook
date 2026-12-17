module

public import LocalPerfectoid.Questions.Q30.RangePrincipal

/-!
# Rational endpoint estimates on the uniform graph

A single Laurent shift controls the disc and all additional variables.
Once density is established there is no further approximation hypothesis
in the one-variable presentation of the overlap.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Disc Patching
variable {F : Type} [Field F] {l r t : ℝ}

theorem monomial_mul_inv (e : Exp) :
    monomial (F := F) l r (-e) * monomial l r e = 1 := by
  apply Subtype.ext
  change C (term (-e) 1) * C (term e 1) = (1 : Raw F l r)
  rw [← map_mul, term_mul, neg_add_cancel, mul_one, term_one, map_one]

theorem monomial_decay (hl : l ≤ t) (hr : t ≤ r) (e : Exp) (c : ℝ) (hc : 0 ≤ c)
    (hd : ∀ (x : SectionRing F l r) (j : ℕ),
      ‖term e 1 ^ j * x‖ ≤ max ‖ev hl hr x‖ (c ^ j * ‖x‖))
    (x : Piece F l r) (j : ℕ) :
    ‖monomial l r e ^ j * x‖ ≤ max ‖restrict hl le_rfl hr x‖ (c ^ j * ‖x‖) := by
  change ‖C (term e 1) ^ j * x.val‖ ≤ _
  apply Disc.norm_le
  intro n
  rw [← map_pow, entry_C_mul]
  exact (hd _ _).trans (max_le_max (entry_bound n (restrict hl le_rfl hr x).val)
    (mul_le_mul_of_nonneg_left (entry_bound n x.val) (pow_nonneg hc j)))

theorem endpoint (n : ℕ) (hl : l ≤ t) (hr : t ≤ r)
    (hd : DenseRange (restrict (F := F) hl le_rfl hr))
    (e : Exp) (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (hv : ‖ev hl hr (term (-e) 1 : SectionRing F l r)‖ = 1)
    (hdec : ∀ (x : SectionRing F l r) (j : ℕ),
      ‖term e 1 ^ j * x‖ ≤ max ‖ev hl hr x‖ (c ^ j * ‖x‖)) :
    Endpoint (restrict (F := F) hl le_rfl hr) ∧ Endpoint (shrink (F := F) n hl le_rfl hr) := by
  have h : ‖restrict hl le_rfl hr (monomial (F := F) l r (-e))‖ ≤ 1 := by
    change ‖rawRes hl le_rfl hr (C (term (-e) 1 : SectionRing F l r))‖ ≤ 1
    apply Disc.norm_le
    intro m
    rw [raw_entry, entry_C]
    split
    · exact hv.le
    simp
  have hdec' := monomial_decay hl hr e c hc hdec
  exact ⟨endpoint_of_decay _ hd (restrict_le _ _ _) _ _ (monomial_mul_inv e) h c hc hc' hdec',
    Restricted.gauss_endpoint n (restrict_cont ..) hd (restrict_le _ _ _) _ _
      (monomial_mul_inv e) h c hc hc' hdec'⟩

theorem left_endpoint (n : ℕ) (q : ℚ) (hl : l < q)
    (hd : DenseRange (restrict (F := F) hl.le le_rfl le_rfl)) :
    Endpoint (restrict (F := F) hl.le le_rfl le_rfl) ∧
      Endpoint (shrink (F := F) n hl.le le_rfl le_rfl) := by
  have he : (q : ℝ) * q.den = (q.num : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_pos.ne')]
  obtain ⟨hpos, hlt, hone, hdec⟩ := left_decay (k := Residue F) hl _ _ q.den_pos he
  exact endpoint n hl.le le_rfl hd (q.num, q.den) _ hpos.le hlt hone hdec

theorem right_endpoint (n : ℕ) (q : ℚ) (hr : (q : ℝ) < r)
    (hd : DenseRange (restrict (F := F) le_rfl le_rfl hr.le)) :
    Endpoint (restrict (F := F) le_rfl le_rfl hr.le) ∧
      Endpoint (shrink (F := F) n le_rfl le_rfl hr.le) := by
  have he : (q : ℝ) * q.den = (q.num : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_pos.ne')]
  obtain ⟨hpos, hlt, hone, hdec⟩ := right_decay (k := Residue F) hr _ _ q.den_pos he
  exact endpoint n le_rfl hr.le hd (-(q.num, (q.den : ℤ))) _ hpos.le hlt hone hdec

end ScottishThirty.Deformation.Range
end
