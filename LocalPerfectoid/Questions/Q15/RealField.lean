module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Ideal.Basic

/-! # Realising the rank-one case of the valuation-domain dichotomy -/

@[expose] public section
noncomputable section
namespace ScottishFifteen

set_option maxHeartbeats 1000000

variable {V : Type} [CommRing V] [IsDomain V]
  {K Γ : Type} [Field K] [Algebra V K] [LinearOrderedCommGroupWithZero Γ]

omit [IsDomain V] in
/-- Failure of the Archimedean property yields an element in every power
of the principal ideal of a nonzero nonunit. -/
private theorem arch_of_integral (v : Valuation K Γ) (hv : v.Integers V)
    (hs : Function.Surjective v)
    (h : ¬ ∃ b y : V, b ≠ 0 ∧ y ≠ 0 ∧ ¬ IsUnit y ∧ ∀ n : ℕ, y^n ∣ b) :
    MulArchimedean Γ := by
  have lift (z : Γ) (hz : 1 < z) :
      ∃ a : V, a ≠ 0 ∧ ¬ IsUnit a ∧ v (algebraMap V K a) = z⁻¹ := by
    obtain ⟨x,hx⟩ := hs (z⁻¹)
    have hx1 := hx.trans_lt (inv_lt_one_of_one_lt₀ hz)
    obtain ⟨a,rfl⟩ := hv.exists_of_le_one hx1.le
    exact ⟨a,hv.valuation_pos_iff_ne_zero.mp ((inv_pos.mpr (zero_lt_one.trans hz)).trans_eq
      hx.symm),fun hu ↦ hx1.ne (hv.isUnit_iff_valuation_eq_one.mp hu),hx⟩
  refine ⟨fun x {t} ht ↦ ?_⟩
  by_contra! hx
  have hx' : 1 < x := by simpa using hx 0
  obtain ⟨b,hb,-,hbv⟩ := lift x hx'
  obtain ⟨y,hy,hnu,hyv⟩ := lift t ht
  refine h ⟨b,y,hb,hy,hnu,fun n ↦ ?_⟩
  apply hv.dvd_of_le
  rw [hbv,map_pow,map_pow,hyv,inv_pow]
  exact (inv_le_inv₀ (zero_lt_one.trans hx') (pow_pos (zero_lt_one.trans ht) n)).mpr (hx n).le

private theorem rank_one (v : Valuation K Γ) (hv : v.Integers V)
    (hn : ¬ IsField V)
    (h : ¬ ∃ b y : V, b ≠ 0 ∧ y ≠ 0 ∧ ¬ IsUnit y ∧ ∀ n : ℕ, y^n ∣ b) :
    Nonempty v.RankOne := by
  obtain ⟨a,ha,ha'⟩ := Ring.exists_not_isUnit_of_not_isField hn
  have : v.IsNontrivial := ⟨algebraMap V K a,(hv.valuation_pos_iff_ne_zero.mpr ha).ne',
    fun he ↦ ha' (hv.isUnit_iff_valuation_eq_one.mpr he)⟩
  have hr : v.restrict.Integers V := {
    hom_inj := hv.hom_inj
    map_le_one := fun x ↦ v.restrict_le_one_iff.mpr (hv.map_le_one x)
    exists_of_le_one := fun _ hx ↦ hv.exists_of_le_one (v.restrict_le_one_iff.mp hx)
  }
  exact Valuation.nonempty_rankOne_iff_mulArchimedean.mpr
    (arch_of_integral v.restrict hr
      (MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective (v : K →*₀ Γ)) h)

/-- The fraction field carries an ultrametric absolute value with the given
valuation domain as its unit ball whenever the higher-rank obstruction fails. -/
theorem real_field (V : Type) [CommRing V] [IsDomain V] [ValuationRing V]
    (hn : ¬ IsField V)
    (h : ¬ ∃ b y : V, b ≠ 0 ∧ y ≠ 0 ∧ ¬ IsUnit y ∧ ∀ n : ℕ, y^n ∣ b) :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
      (_ : Algebra V K) (_ : IsFractionRing V K),
      ∀ x : K, ‖x‖ ≤ 1 ↔ ∃ v : V, algebraMap V K v = x := by
  let K := FractionRing V
  let Γ := ValuationRing.ValueGroup V K
  let v := ValuationRing.valuation V K
  let : Valued K Γ := Valued.mk' v
  let : (Valued.v (R := K) (Γ₀ := Γ)).RankOne :=
    (rank_one v (ValuationRing.integers V K) hn h).some
  let : NontriviallyNormedField K := Valued.toNontriviallyNormedField K Γ
  have : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
      (Valued.isNonarchimedean_norm K Γ)
  refine ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,fun x ↦ ?_⟩
  exact Valued.toNormedField.norm_le_one_iff.trans
    ((v.mem_integer_iff x).symm.trans (ValuationRing.mem_integer_iff V K x))

end ScottishFifteen
end
