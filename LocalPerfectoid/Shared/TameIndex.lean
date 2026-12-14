module

public import LocalPerfectoid.Shared.TameRamification
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

/-!
# Ramification as an actual index of value groups

For an extension of a discretely valued field with parameter `t`, the
denominator bound on norms is equivalent to the value-group index dividing
the given denominator.
-/

noncomputable section
namespace ScottishBookTame
section Group

variable {K : Type*} [NormedField K]

/-- The multiplicative value group inside the real units. -/
def normGroup (F : Subfield K) : Subgroup ℝˣ where
  carrier := {u : ℝˣ | ∃ x ∈ F, ‖x‖ = (u : ℝ)}
  one_mem' := ⟨1, F.one_mem, norm_one⟩
  mul_mem' := by
    rintro u v ⟨x, hx, hu⟩ ⟨y, hy, hv⟩
    exact ⟨x * y, F.mul_mem hx hy, by rw [norm_mul, hu, hv, Units.val_mul]⟩
  inv_mem' := by
    rintro u ⟨x, hx, hu⟩
    exact ⟨x⁻¹, F.inv_mem hx, by rw [norm_inv, hu, Units.val_inv_eq_inv_val]⟩

/-- The ramification index, with zero for infinite index. -/
def normIndex (F L : Subfield K) : ℕ := (normGroup F).relIndex (normGroup L)

theorem normGroup_mono {F L : Subfield K} (h : F ≤ L) : normGroup F ≤ normGroup L := by
  rintro v ⟨x, hx, hv⟩
  exact ⟨x, h hx, hv⟩

variable {t : K} {F L : Subfield K} (ht : 0 < ‖t‖) (htF : t ∈ F)
  (hF : ∀ x ∈ F, x ≠ 0 → ∃ m : ℤ, ‖x‖ = ‖t‖ ^ m)

include ht htF hF in
theorem normGroup_discrete :
    normGroup F = Subgroup.zpowers (Units.mk0 ‖t‖ ht.ne') := by
  apply le_antisymm
  · rintro a ⟨x, hx, hax⟩
    have hx0 : x ≠ 0 := fun h => a.ne_zero (by rw [← hax, h, norm_zero])
    obtain ⟨m, hm⟩ := hF x hx hx0
    refine ⟨m, Units.ext ?_⟩
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← hm, hax]
  · exact Subgroup.zpowers_le.mpr ⟨t, htF, rfl⟩

include ht htF hF in
theorem valueBound_iff_normIndex_dvd [IsAlgClosed K] (hFL : F ≤ L)
    {e : ℕ} (he : 0 < e) : ValueBound t e L ↔ normIndex F L ∣ e := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq t he
    have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr fun h0 => ht.ne'
      (by rw [← hu, h0, zero_pow he.ne', norm_zero])
    let b := Units.mk0 ‖u‖ hu0.ne'
    have hb : b ^ (e : ℤ) = Units.mk0 ‖t‖ ht.ne' := by
      apply Units.ext
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
      exact (norm_pow u e).symm.trans (congrArg norm hu)
    have hle : normGroup L ≤ Subgroup.zpowers b := by
      rintro a ⟨x, hx, hax⟩
      have hx0 : x ≠ 0 := fun h0 => a.ne_zero (by rw [← hax, h0, norm_zero])
      obtain ⟨m, hm⟩ := h x hx hx0
      refine ⟨m, Units.ext ?_⟩
      rw [Units.val_zpow_eq_zpow_val, ← hax]
      change ‖u‖ ^ m = ‖x‖
      rw [← norm_zpow]
      apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) he.ne').mp
      rw [hm, norm_zpow, ← zpow_natCast (‖u‖ ^ m) e, ← zpow_mul,
        zpow_mul', zpow_natCast, ← norm_pow, hu]
    have hd := Subgroup.relIndex_mul_relIndex _ _ _ (normGroup_mono hFL) hle
    apply (dvd_of_mul_right_eq _ hd).trans
    rw [normGroup_discrete ht htF hF, ← hb, Subgroup.relIndex_zpowers_zpow,
      Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast]
    exact Nat.gcd_dvd_left _ _
  · rintro ⟨n, hn⟩ x hx hx0
    let a := Units.mk0 ‖x‖ (norm_pos_iff.mpr hx0).ne'
    have ha : a ∈ normGroup L := ⟨x, hx, rfl⟩
    have hae : a ^ e ∈ normGroup F := by
      rw [hn, pow_mul]
      exact (normGroup F).pow_mem ((normGroup F).pow_relIndex_mem ha) _
    rw [normGroup_discrete ht htF hF] at hae
    obtain ⟨m, hm⟩ := hae
    refine ⟨m, ?_⟩
    have hh := congrArg Units.val hm.symm
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_pow_eq_pow_val] at hh
    exact hh

end Group

namespace Model

variable (p : ℕ) [Fact p.Prime]

/-- Intrinsic description of the completed maximal tame extension, directly
using the relative index of value groups in each finite extension of the
embedded Laurent series field. -/
theorem completedTame_eq_closure_index :
    (completedTame p : Set (K p)) = closure
      {z | ∃ L : IntermediateField (baseMap p).fieldRange (K p),
        FiniteDimensional (baseMap p).fieldRange L ∧ z ∈ L ∧
        (normIndex (baseMap p).fieldRange L.toSubfield).Coprime p} := by
  rw [completedTame_eq_closure_union]
  congr 1
  ext z
  have hh (L : IntermediateField (baseMap p).fieldRange (K p)) {e : ℕ} (he : 0 < e) :
      ValueBound (t p) e L.toSubfield ↔ normIndex (baseMap p).fieldRange L.toSubfield ∣ e :=
    valueBound_iff_normIndex_dvd (t_pos p)
      ((baseMap p).mem_fieldRange_self (parameter p))
      (fun _ => base_norm p) (fun a ha => L.algebraMap_mem ⟨a, ha⟩) he
  constructor
  · rintro ⟨L, hL, hz, e, he, hc, hv⟩
    exact ⟨L, hL, hz, Nat.Coprime.of_dvd_left ((hh L he).mp hv) hc⟩
  · rintro ⟨L, hL, hz, hc⟩
    have he : 0 < normIndex (baseMap p).fieldRange L.toSubfield := by
      apply Nat.pos_of_ne_zero
      intro h
      rw [h, Nat.coprime_zero_left] at hc
      exact (Fact.out : p.Prime).ne_one hc
    exact ⟨L, hL, hz, _, he, hc, (hh L he).mpr (dvd_refl _)⟩

end Model

end ScottishBookTame
