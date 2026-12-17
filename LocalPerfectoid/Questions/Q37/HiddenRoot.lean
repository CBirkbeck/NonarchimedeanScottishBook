module

public import LocalPerfectoid.Questions.Q37.ThirtySevenFieldCoeff
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.Adjoin.Basic

/-! A discrete valuation ring in characteristic two with an inseparable completion. -/

@[expose] public section

noncomputable section

namespace ScottishThirtySeven.Ramified

open PowerSeries Filter

abbrev Series := PowerSeries CoordField

/-- Coefficientwise partial derivatives. -/
def D (i : ℕ) : Series →+ Series where
  toFun f := mk fun n ↦ coordDeriv i (coeff n f)
  map_zero' := by ext n; simp
  map_add' a b := by ext n; simp

@[simp] lemma coeff_D (i n : ℕ) (f : Series) :
    coeff n (D i f) = coordDeriv i (coeff n f) := by simp [D]

lemma D_mul (i : ℕ) (a b : Series) :
    D i (a * b) = a * D i b + D i a * b := by
  ext n
  simp only [coeff_D, coeff_mul, map_sum, coordDeriv_mul, Finset.sum_add_distrib, map_add]
  simp_rw [mul_comm (coordDeriv i _)]

lemma D_one (i : ℕ) : coordDeriv i 1 = 0 := by
  simpa using (coordDeriv_mul i 1 1)

@[simp] lemma D_X (i : ℕ) : D i X = 0 := by
  ext n
  simp only [coeff_D, coeff_X, map_zero]
  split <;> simp [D_one]

/-- All sufficiently late partial derivatives vanish on the entire series. -/
def small : Subring Series where
  carrier := {f | ∀ᶠ i in atTop, D i f = 0}
  zero_mem' := Eventually.of_forall fun _ ↦ map_zero _
  one_mem' := Eventually.of_forall fun i ↦ by
    ext n
    simp only [coeff_D, coeff_one, map_zero]
    split <;> simp [D_one]
  add_mem' := by
    intro a b ha hb
    filter_upwards [ha, hb] with i h k using by simp [h, k]
  neg_mem' := by
    intro a ha
    filter_upwards [ha] with i h using by simp [h]
  mul_mem' := by
    intro a b ha hb
    filter_upwards [ha, hb] with i h k using by simp [D_mul, h, k]

lemma square_mem (f : Series) : f ^ 2 ∈ small := by
  apply Eventually.of_forall
  intro i
  have htwo : (2 : Series) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg PowerSeries.C
      (CharTwo.two_eq_zero : (2 : CoordField) = 0)
  rw [sq, D_mul, mul_comm (D i f), ← two_mul, htwo, zero_mul]

/-- Divisibility in the larger DVR reflects down to the subring. -/
lemma reflects {f g : small} (h : f.val ∣ g.val) : f ∣ g := by
  by_cases hf : f.val = 0
  · have hg := zero_dvd_iff.mp (hf ▸ h : (0 : Series) ∣ g.val)
    rw [show g = 0 from Subtype.ext hg]
    exact dvd_zero _
  obtain ⟨c, hc⟩ := h
  refine ⟨⟨c, ?_⟩, Subtype.ext hc⟩
  have hm : f.val * c ∈ small := hc ▸ g.property
  filter_upwards [f.property, hm] with i hi hi'
  simpa [D_mul, hi, hf] using hi'

instance : IsPrincipalIdealRing small := by
  classical
  constructor
  intro I
  by_cases h : ∃ n : ℕ, ∃ f ∈ I, f.val ≠ 0 ∧ f.val.order.toNat = n
  · obtain ⟨f, hf, hne, he⟩ := Nat.find_spec h
    refine ⟨f, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr hf)⟩
    intro g hg
    rw [Ideal.mem_span_singleton]
    apply reflects
    by_cases hz : g.val = 0
    · rw [hz]; exact dvd_zero _
    have hle : f.val.order.toNat ≤ g.val.order.toNat := by
      rw [he]
      exact Nat.find_min' h ⟨g, hg, hz, rfl⟩
    have hu := isUnit_divided_by_X_pow_order hne
    have hd : f.val ∣ X ^ f.val.order.toNat := by
      obtain ⟨a, ha⟩ := (hu.dvd : _ ∣ (1 : Series))
      refine ⟨a, ?_⟩
      calc
        _ = (X ^ f.val.order.toNat * f.val.divXPowOrder) * a := by
          rw [mul_assoc, ← ha, mul_one]
        _ = _ := by rw [X_pow_order_mul_divXPowOrder]
    exact hd.trans ((pow_dvd_pow X hle).trans X_pow_order_dvd)
  · refine ⟨0, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr I.zero_mem)⟩
    intro g hg
    have hz : g.val = 0 := by
      by_contra hn
      exact h ⟨_, g, hg, hn, rfl⟩
    rw [show g = 0 from Subtype.ext hz]
    exact Submodule.zero_mem _

end ScottishThirtySeven.Ramified
