module

public import LocalPerfectoid.Questions.Q30.PairBounds
public import LocalPerfectoid.Questions.Q30.RangeCommute
public import LocalPerfectoid.Questions.Q30.Lifts

/-!
# Paired lifts on the actual interval

Expand a Laurent monomial with one word at each participating even
index. A passive coefficient permits all unused odd letters as well as
squares. The formulas commute with every Gauss evaluation.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Annulus.Paired Correction Radii

variable {F : Type} [Field F] {l r u t : ℝ}

/-- Constants for all the operators, including odd letters other than the roots. -/
def Passive (z : Residue F) : Prop :=
  (∀ t i, diffRoot t i z = 0) ∧ ∀ t i, diff t t i z = 0

def evenVars (l r : ℝ) (i : ℕ) : Letter → SectionRing F l r :=
  c l r ∘ symbol (2 * i)

theorem ev_even (hl : l ≤ u) (hr : u ≤ r) (i : ℕ) :
    ev hl hr ∘ evenVars (F := F) l r i = evenVars u u i :=
  funext fun _ ↦ ev_c hl hr _

theorem δ_even (i : ℕ) (hi : u ≤ s i) (x : Letter) :
    δ i hi (evenVars (F := F) u u i x) =
      value (unit (1, 0)) (unit (0, 1)) (evenVars u u i) (table (s i) x) := by
  rw [evenVars, Function.comp_apply, δ_const]
  exact (Rational.diff_X (F := F) (c u u) (weights u u i) (2 * i, x)).trans (ite_eq_left rfl)

theorem δ_other (i : ℕ) (hi : u ≤ s i) (j : ℕ) (hj : j ≠ i) (x : Letter) :
    δ i hi (evenVars (F := F) u u j x) = 0 := by
  rw [evenVars, Function.comp_apply, δ_const]
  exact (Rational.diff_X (F := F) (c u u) (weights u u i) (2 * j, x)).trans
    (ite_eq_right (show 2 * j ≠ 2 * i by omega))

namespace PairedLift
variable (S : Shifts t) (z : Residue F) (E : Finset ℕ) (f : ℕ → Word) (d m : ℤ)

def corrected (l r : ℝ) (J : Finset ℕ) : SectionRing F l r :=
  S.entry (unit (1, 0)) (unit (0, 1)) (evenVars l r) (c l r z) E f d m J

theorem outside (J : Finset ℕ) (h : ¬ J ⊆ E) :
    corrected S z E f d m l r J = 0 := by
  simp [corrected, Shifts.entry, mixed, h]

theorem free_zero {i : ℕ} {J : Finset ℕ} (h : i ∈ J) (hs : s i < t) :
    corrected S z E f d m l r J = 0 :=
  S.entry_free _ _ _ _ _ _ _ _ h hs

theorem ev_pair (hl : l ≤ u) (hr : u ≤ r) (i : ℕ) :
    let g := S.pair (unit (1, 0)) (unit (0, 1)) (evenVars (F := F) l r) m f i
    (ev hl hr g.1, ev hl hr g.2) =
      S.pair (unit (1, 0)) (unit (0, 1)) (evenVars u u) m f i := by
  have he := map_wordPair _ _ (evenVars (F := F) l r i) _ _ (ev hl hr) (ev_power hl hr)
    (decide (0 ≤ m)) (s i) t (S.H i) (S.N i) (f i)
  rw [ev_even] at he
  simp only [Shifts.pair, map_mul, ev_power]
  have he₁ := congrArg Prod.fst he
  have he₂ := congrArg Prod.snd he
  exact Prod.ext he₁ (congrArg (power (unit (1, 0)) (unit (0, 1)) 1 0 * ·) he₂)

theorem ev_corrected (hl : l ≤ u) (hr : u ≤ r) (J : Finset ℕ) :
    ev hl hr (corrected S z E f d m l r J) = corrected S z E f d m u u J := by
  by_cases h : J ⊆ E
  · simp only [corrected, Shifts.entry, mixed, h, ↓reduceIte, map_mul, ev_power, ev_c, map_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    have he := ev_pair (F := F) S f m hl hr j
    by_cases hj : j ∈ J
    · rw [ite_eq_left hj, ite_eq_left hj]; exact congrArg Prod.snd he
    · rw [ite_eq_right hj, ite_eq_right hj]; exact congrArg Prod.fst he
  · rw [outside _ _ _ _ _ _ J h, map_zero, outside _ _ _ _ _ _ J h]

def raw : Fibre F t :=
  term (d, m) (z * ∏ i ∈ E, (f i).eval (symbol (2 * i)))

theorem error (hl : l ≤ t) (hr : t ≤ r) :
    ‖raw (t := t) z E f d m - ev hl hr (corrected S z E f d m l r ∅)‖ ≤
      S.error * Real.exp (t * m - d) := by
  rw [ev_corrected, raw, term_const, map_mul, map_prod, ← mul_assoc, ← power_eq]
  simp only [Word.eval, map_list_prod, List.map_map]
  exact S.entry_error (X := evenVars t t) (fun _ _ ↦ const_le _) gauss (const_le z) E f d m

theorem bound (hl : l ≤ r) (J : Finset ℕ)
    (hi : ∀ u, l ≤ u → u ≤ r → if 0 ≤ m then a ≤ u ∧ u ≤ t else t ≤ u ∧ u ≤ b) :
    ‖corrected S z E f d m l r J‖ ≤ S.bound * Real.exp (t * m - d) := by
  have hg (u : ℝ) (h : l ≤ u) (k : u ≤ r) :
      ‖ev h k (corrected S z E f d m l r J)‖ ≤ S.bound * Real.exp (t * m - d) := by
    rw [ev_corrected]
    exact S.entry_bound (X := evenVars u u) (fun _ _ ↦ const_le _) gauss
      (const_le z) E f d m J (hi u h k)
  rw [endpoints hl]
  exact max_le (hg l le_rfl hl) (hg r hl le_rfl)

end PairedLift
end ScottishThirty.Deformation.Range
end
