module
public import LocalPerfectoid.Questions.Q35.ResidueApprox

/-!
# Realising a valuation by real ratios

If every value upstairs is a ratio of values from the base, a fixed
realisation of the base gives a unique, normalised, real-valued extension.
-/
@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Obstruction.RealLift
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology Filter
open scoped NNReal
variable {A B : Type*} [CommRing A] [CommRing B] {v : A → ℝ}

def val (h : Ultra v) : Valuation A ℝ≥0 where
  toFun a := ⟨v a,h.nonneg a⟩
  map_zero' := Subtype.ext h.zero
  map_one' := Subtype.ext h.one
  map_mul' a b := Subtype.ext (h.mul a b)
  map_add_le_max' a b := by
    have hneg : v (-b) ≤ v b := by
      simpa only [h.zero,zero_sub,max_eq_right (h.nonneg b)] using h.sub 0 b
    change v (a+b) ≤ max (v a) (v b)
    simpa only [sub_neg_eq_add] using (h.sub a (-b)).trans
      (max_le (le_max_left (v a) (v b)) (hneg.trans (le_max_right _ _)))

theorem pow (h : Ultra v) (a : A) (n : ℕ) : v (a ^ n) = (v a)^n := by
  induction n with
  | zero => simp [h.one]
  | succ n ih => rw [pow_succ,h.mul,ih,pow_succ]

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (f : A →+* B) (y : Valuation B Γ)

def Represents (b : B) (r : ℝ) (v : A → ℝ) : Prop :=
  ∃ a c : A, 0 < v c ∧ y b * y (f c) = y (f a) ∧ r * v c = v a

variable (h : Ultra v) (hv : ∀ a c : A, y (f a) ≤ y (f c) ↔ v a ≤ v c)
include h hv

theorem pos (a : A) : 0 < y (f a) ↔ 0 < v a := by
  simpa only [map_zero,h.zero,not_le] using not_congr (hv a 0)

theorem represents_le {a b : B} {r s : ℝ}
    (ha : Represents f y a r v) (hb : Represents f y b s v) : y a ≤ y b ↔ r ≤ s := by
  obtain ⟨a',c,hc,hy,hr⟩ := ha
  obtain ⟨b',d,hd,hy',hs⟩ := hb
  have hk := hv (a'*d) (b'*c)
  simp only [map_mul,h.mul,← hy,← hy',← hr,← hs] at hk
  rw [mul_right_comm (y b),mul_right_comm s] at hk
  rwa [mul_le_mul_iff_left₀ ((pos f y h hv d).mpr hd),
    mul_le_mul_iff_left₀ ((pos f y h hv c).mpr hc),mul_le_mul_iff_left₀ hd,
    mul_le_mul_iff_left₀ hc] at hk

theorem represents_eq {a : B} {r s : ℝ}
    (ha : Represents f y a r v) (hb : Represents f y a s v) : r = s :=
  le_antisymm ((represents_le f y h hv ha hb).mp le_rfl) ((represents_le f y h hv hb ha).mp le_rfl)

theorem extension
    (hd : ∀ b : B, y b ≠ 0 → ∃ a c : A, y (b * f c - f a) < y (b * f c)) :
    ∃ w : B → ℝ, Ultra w ∧ (∀ b d, y b ≤ y d ↔ w b ≤ w d) ∧
      (∀ a, w (f a) = v a) ∧
      ∀ w' : B → ℝ, Ultra w' → (∀ b d, y b ≤ y d ↔ w' b ≤ w' d) →
        (∀ a, w' (f a) = v a) → w' = w := by
  have hrep (b : B) : ∃ r, Represents f y b r v := by
    by_cases hb : y b = 0
    · exact ⟨0,0,1,by rw [h.one]; exact zero_lt_one,by rw [hb,zero_mul,map_zero,map_zero],
        by rw [zero_mul,h.zero]⟩
    obtain ⟨a,c,hc⟩ := hd b hb
    have hcp : 0 < v c := by
      apply (pos f y h hv c).mp
      by_contra! h'
      rw [map_mul,nonpos_iff_eq_zero.mp h',mul_zero] at hc
      exact (not_lt_of_ge zero_le hc)
    have he : y (f a) = y (b * f c) :=
      y.map_eq_of_sub_lt (by rw [y.map_sub_swap];exact hc)
    exact ⟨v a / v c,a,c,hcp,by rw [he,map_mul],div_mul_cancel₀ _ hcp.ne'⟩
  choose w hw using hrep
  have hle (a b : B) := represents_le f y h hv (hw a) (hw b)
  have hmap (a : A) : w (f a) = v a := by
    exact represents_eq f y h hv (hw _) ⟨a,1,by rw [h.one]; exact zero_lt_one,
      by simp,by rw [h.one,mul_one]⟩
  have h0 : w 0 = 0 := by simpa only [map_zero,h.zero] using hmap 0
  refine ⟨w,⟨h0,?_,?_,?_,?_⟩,hle,hmap,?_⟩
  · simpa only [map_one,h.one] using hmap 1
  · intro a; rw [← h0]; exact (hle 0 a).mp (by simp)
  · intro a b
    obtain ⟨a',c,hc,ha,hr⟩ := hw a
    obtain ⟨b',d,hd,hb,hs⟩ := hw b
    refine represents_eq f y h hv (hw _) ⟨a'*b',c*d,by rw [h.mul];exact mul_pos hc hd,?_,?_⟩
    · simp only [map_mul]
      rw [mul_mul_mul_comm,ha,hb]
    · rw [h.mul,h.mul,mul_mul_mul_comm,hr,hs]
  · intro a b
    rcases le_total (y a) (y b) with h|h
    · exact ((hle _ _).mp ((y.map_sub a b).trans (max_le h le_rfl))).trans (le_max_right _ _)
    · exact ((hle _ _).mp ((y.map_sub a b).trans (max_le le_rfl h))).trans (le_max_left _ _)
  · intro w' h' hle' hm
    funext b
    obtain ⟨a,c,hc,hy,he⟩ := hw b
    have hEq : w' (b * f c) = w' (f a) := by
      rw [← map_mul] at hy
      exact le_antisymm ((hle' _ _).mp hy.le) ((hle' _ _).mp hy.ge)
    rw [h'.mul,hm,hm,← he] at hEq
    exact mul_right_cancel₀ hc.ne' hEq

end LocalPerfectoid.ScottishBook.Obstruction.RealLift
end
