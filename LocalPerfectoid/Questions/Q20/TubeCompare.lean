module
public import LocalPerfectoid.Questions.Q20.TubeTest

/-! # Changing precision without compatible approximation choices -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.Tube
open TauCeti TauCeti.Perfectoid TauCeti.Huber TauCeti.ValuationSpectrum Function Filter Topology
open scoped nonZeroDivisors

variable {M K : Type} [CommRing M] [CommRing K] [Algebra M K]
    {p : ℕ} [hp : Fact p.Prime] {π : M} (hd : π ^ p ∣ (p : M))
    (L : Subalgebra M K) [hK : IsLocalization.Away π K]
include hK

local notation "v" => (algebraMap M L π)
local notation "j" => (algebraMap M K)

omit hK hp in
theorem compare {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation M Γ)
    (hw : ∀ b : M, w b ≠ 0 → ∃ n : ℕ, ∀ c : M, w ((p : M) ^ n * c) < w b)
    (hb : ∀ b, w b ≤ 1) (hπ : w π < 1) (hpπ : w p ≤ w π) {k : ℕ} {f g g' : M}
    (h : Approx p (k + 1) f g) (h' : Approx p (k + 2) f g')
    (hg : w g' ≤ w π ^ (k + 1)) : w f ≤ w π ^ (k + 1) ∧ w g ≤ w π ^ (k + 1) := by
  have hu := hpπ.trans_lt hπ
  have he := pow_le_pow_left₀ zero_le hpπ (k + 1)
  have he' : w p ^ (k + 2) ≤ w π ^ (k + 1) := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right' hu.le).trans he
  have hf : w f ≤ w π ^ (k + 1) := by
    have ht := (h' _ w hw hb).trans ((mul_le_of_le_one_left' hu.le).trans (max_le hg he'))
    calc w f = w (f - g' + g') := by rw [sub_add_cancel]
         _ ≤ _ := (w.map_add _ _).trans (max_le ht hg)
  refine ⟨hf, ?_⟩
  by_contra! hx
  have ha := h _ w hw hb
  rw [max_eq_left (he.trans hx.le)] at ha
  have ha' := ha.trans_lt (mul_lt_of_lt_one_left (zero_le.trans_lt hx) hu)
  exact (hf.trans_lt hx).ne (w.map_eq_of_sub_lt ha')

include hd in
theorem integral_pair {k : ℕ} {f g g' : M}
    (h : Approx p (k + 1) f g) (h' : Approx p (k + 2) f g')
    {t : K} (ht : t ∈ L) (hg : j π ^ (k + 1) * t = j g') {x : K}
    (hx : j π ^ (k + 1) * x = j f ∨ j π ^ (k + 1) * x = j g) : IsIntegral L x := by
  apply test hd L
  intro Γ _ w hb hπ hc
  have hb' (a : M) := hb _ (L.algebraMap_mem a)
  have hpπ : w (j (p : M)) ≤ w (j π) := by
    obtain ⟨a, ha⟩ := (dvd_pow_self π hp.out.ne_zero).trans hd
    rw [ha, map_mul, map_mul]
    exact mul_le_of_le_one_right' (hb' a)
  have hg' : w (j g') ≤ w (j π) ^ (k + 1) := by
    rw [← hg, map_mul, map_pow]
    exact mul_le_of_le_one_right' (hb _ ht)
  have he : w (j f) ≤ w (j π) ^ (k + 1) ∧ w (j g) ≤ w (j π) ^ (k + 1) :=
    compare (w.comap j) hc hb' hπ hpπ h h' hg'
  have hn := ((IsLocalization.Away.algebraMap_isUnit (S := K) π).map w).ne_zero
  have hz : w (j π ^ (k + 1) * x) ≤ w (j π) ^ (k + 1) := hx.elim
    (fun e ↦ e.symm ▸ he.1) (fun e ↦ e.symm ▸ he.2)
  rw [map_mul, map_pow] at hz
  exact le_of_mul_le_mul_left (hz.trans (mul_one _).symm.le) (pow_pos (pos_of_ne_zero hn) _)

end ScottishTwenty.Purity.Tube
end
