module

public import LocalPerfectoid.Questions.Q30.PairLifts

/-!
# The paired equations on every active Gauss fibre

The scaled second component b of each factor is π times the derivative
of its first component a when the index is constrained. In particular
b is killed by the same derivative in characteristic two.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range.PairedLift
open Annulus Annulus.Paired Correction Radii

variable {F : Type} [Field F] {l r u t : ℝ}

def coord (l r : ℝ) (i : ℕ) : SectionRing F l r :=
  c l r (symbol (2 * i + 1) (.initial 0))

theorem coord_root (u : ℝ) (i j : ℕ) :
    rootOp u j (coord (F := F) u u i) = if j = i then 1 else 0 := by
  rw [coord, rootOp_const]
  have he := Rational.diff_X (F := F) (c u u) (dv F u j) (root i)
  refine he.trans ?_
  by_cases h : j = i
  · subst j; simp [dv]
  have hn : root i ≠ root j := fun e ↦ by
    have h' : 2 * i + 1 = 2 * j + 1 := congrArg Prod.fst e
    omega
  simp [dv, hn, h]

theorem coord_δ (i j : ℕ) (hj : u ≤ s j) :
    δ j hj (coord (F := F) u u i) = 0 := by
  rw [coord, δ_const]
  exact (Rational.diff_X (F := F) (c u u) (weights u u j) (root i)).trans
    (ite_eq_right (show 2 * i + 1 ≠ 2 * j by omega))

theorem δ_power (i : ℕ) (hi : u ≤ s i) (d m : ℤ) :
    δ (F := F) i hi (power (unit (1, 0)) (unit (0, 1)) d m) = 0 := by
  rw [power_eq, δ_mono]

variable (S : Shifts t) (f : ℕ → Word) (m : ℤ)

abbrev part (F : Type) [Field F] (l r : ℝ) (i : ℕ) : SectionRing F l r × SectionRing F l r :=
  S.pair (unit (1, 0)) (unit (0, 1)) (evenVars l r) m f i

theorem part_off (u : ℝ) (i : ℕ) (D : Fibre F u →+ Fibre F u)
    (hd : ∀ x y, D (x * y) = x * D y + y * D x)
    (hp : ∀ e, D (term e 1) = 0)
    (he : ∀ x, D (evenVars u u i x) = 0) :
    D (part S f m F u u i).1 = 0 ∧ D (part S f m F u u i).2 = 0 := by
  have hp' (a b : ℤ) : D (power (unit (1, 0)) (unit (0, 1)) a b) = 0 := by
    rw [power_eq, hp]
  have h := wordPair_off _ _ (evenVars u u i) D hd hp' he (decide (0 ≤ m)) (s i) t
    (S.H i) (S.N i) (f i)
  refine ⟨h.1, ?_⟩
  unfold part Shifts.pair
  dsimp only
  rw [hd, hp', h.2, mul_zero, mul_zero, add_zero]

theorem part_root (u : ℝ) (i j : ℕ) :
    rootOp u j (part S f m F u u i).1 = 0 ∧
      rootOp u j (part S f m F u u i).2 = 0 :=
  part_off S f m u i _ (rootOp_rule u j) (rootOp_mono u j) (partial_even u i j)

theorem part_other (i j : ℕ) (hj : u ≤ s j) (h : i ≠ j) :
    δ j hj (part S f m F u u i).1 = 0 ∧ δ j hj (part S f m F u u i).2 = 0 :=
  part_off S f m u i _ (δ_rule j hj) (δ_mono j hj) (δ_other j hj i h)

theorem part_rule (i : ℕ) (hi : u ≤ s i) (hm : m < 0 → t ≤ u) :
    term (1, 0) 1 * δ i hi (part S f m F u u i).1 = (part S f m F u u i).2 := by
  have ha : s i < t → decide (0 ≤ m) = true := fun h ↦
    decide_eq_true (le_of_not_gt fun h' ↦ h.not_ge ((hm h').trans hi))
  have H := wordPair_rule _ _ (evenVars (F := F) u u i) _ (δ_rule i hi)
    (δ_power i hi) (δ_even i hi) (decide (0 ≤ m)) t (S.H i) (S.N i) (f i)
    (fun h ↦ (S.lower i h).1) ha
  unfold part Shifts.pair
  dsimp only
  rw [H, power_eq]

variable [CharP F 2]

private theorem square_prod (i : ℕ) (hi : u ≤ s i) (x y : Fibre F u)
    (hx : δ i hi (δ i hi x) = 0) (hy : δ i hi (δ i hi y) = 0) :
    δ i hi (δ i hi (x * y)) = 0 := by
  have : Nontrivial (Fibre F u) := NormOneClass.nontrivial
  let : CharP (Fibre F u) 2 := charP_of_injective_ringHom (c (k := Residue F) u u).injective 2
  rw [δ_rule, map_add, δ_rule, δ_rule, hx, hy, mul_zero, mul_zero, zero_add, zero_add,
    mul_comm (δ i hi y), ← two_mul, show (2 : Fibre F u) = 0 by
      simpa using CharP.cast_eq_zero (Fibre F u) 2, zero_mul]

private theorem square_part (i : ℕ) (hi : u ≤ s i) :
    δ i hi (δ i hi (part S f m F u u i).1) = 0 := by
  have : Nontrivial (Fibre F u) := NormOneClass.nontrivial
  let : CharP (Fibre F u) 2 := charP_of_injective_ringHom (c (k := Residue F) u u).injective 2
  let Y := evenVars (F := F) u u i
  have hx (x : Letter) : δ i hi (δ i hi (Y x)) = 0 :=
    square_letter _ _ Y _ (δ_rule i hi) (δ_power i hi) (δ_even i hi) x
  have hw (xs : List Letter) : δ i hi (δ i hi (xs.map Y).prod) = 0 := by
    induction xs with
    | nil =>
      rw [List.map_nil, List.prod_nil, ← term_one (l := u) (r := u), δ_mono, map_zero]
    | cons x xs ih =>
      rw [List.map_cons, List.prod_cons]
      exact square_prod i hi _ _ (hx x) ih
  change δ i hi (δ i hi ((f i).eval Y - Correction.change _ _ (Y ∘ tagged) _ _ _ _ _ _)) = 0
  rw [map_sub, map_sub, Word.eval, hw]
  unfold Correction.change
  split <;> split
  · exact sub_eq_zero.mpr (square_prod i hi _ _
      (by rw [δ_power, map_zero]) (hx _)).symm
  · simp
  · simp
  · exact sub_eq_zero.mpr (square_prod i hi _ _
      (by rw [δ_power, map_zero]) (hx _)).symm

theorem part_closed (i : ℕ) (hi : u ≤ s i) (hm : m < 0 → t ≤ u) :
    δ i hi (part S f m F u u i).2 = 0 := by
  rw [← part_rule S f m i hi hm, δ_rule, δ_mono, square_part, mul_zero, mul_zero, add_zero]

end ScottishThirty.Deformation.Range.PairedLift
end
