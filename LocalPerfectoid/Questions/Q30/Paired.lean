module
public import LocalPerfectoid.Questions.Q30.Example
public import LocalPerfectoid.Questions.Q30.Cut

/-!
# Paired correction variables for the uniform graph

The two letters at a lower shift have derivatives `B + z` and `D B`, where
`B` is the shifted high part of the derivative of an earlier word. A single
alphabet suffices. The auxiliary tags `2*h` and `2*h+1` distinguish the
letters `w` and `z`. At upper shifts only `w` is needed. The depth of the
word controls both evaluations of the derivative.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus.Paired
open Correction Radii
variable {s : ℝ}

def w (h : ℤ) (L : ℕ) (f : Word) := Letter.aux (2*h) L f
def z (h : ℤ) (L : ℕ) (f : Word) := Letter.aux (2*h+1) L f

mutual
  def depth : Letter → ℕ
    | .initial _ => 0
    | .aux _ _ f => level f + 1
  def level : Word → ℕ
    | .one => 0
    | .cons x f => max (depth x) (level f)
end

abbrev Table (s : ℝ) := Letter → List (Term s)

/-- The Leibniz rule on the coefficient word. -/
def derive (d : Table s) : List Letter → List (Term s)
  | [] => []
  | x :: xs => ((d x).map fun t => {t with coeff := xs ++ t.coeff}) ++
      ((derive d xs).map fun t => {t with coeff := x :: t.coeff})

def times (x y : Term s) : Term s where
  d := x.d + y.d
  m := x.m + y.m
  coeff := y.coeff
  bound := by push_cast; rw [mul_add]; exact add_le_add x.bound y.bound

/-- Differentiate only the coefficient of each Laurent monomial. -/
def deriveTerms (d : Table s) (xs : List (Term s)) :=
  xs.flatMap fun x => (derive d x.coeff).map (times x)

def singleton (s : ℝ) (x : Letter) : Term s := ⟨0, 0, [x], by simp⟩

def step (d : Table s) : Table s
  | .initial n => [⟨⌈s * n⌉, n, [], Int.le_ceil _⟩]
  | .aux tag L f =>
    let h := tag / 2
    let v := derive d f.letters
    if hs : s * L < h then
      if tag % 2 = 0 then v.map (Term.up h L hs) else []
    else
      let B := high h L hs v
      if tag % 2 = 0 then B ++ [singleton s (z h L f)] else deriveTerms d B

private def Earlier (s : ℝ) (n : ℕ) (xs : List (Term s)) :=
  ∀ x ∈ xs, ∀ y ∈ x.coeff, depth y ≤ n

private def Good (d : Table s) := ∀ x, Earlier s (depth x) (d x)

private theorem depth_le (f : Word) : ∀ x ∈ f.letters, depth x ≤ level f := by
  cases f with
  | one => simp [Word.letters]
  | cons x f =>
    intro y hy
    rw [Word.letters, List.mem_cons] at hy
    rw [level]
    rcases hy with rfl | hy
    · exact le_max_left ..
    · exact (depth_le f _ hy).trans (le_max_right ..)

private theorem earlier_derive {d : Table s} (hd : Good d) {n : ℕ} {l : List Letter}
    (hl : ∀ x ∈ l, depth x ≤ n) : Earlier s n (derive d l) := by
  induction l with
  | nil => simp [Earlier, derive]
  | cons x xs ih =>
    intro t ht y hy
    rw [derive, List.mem_append] at ht
    have hx := hl x (List.mem_cons_self ..)
    have hs : ∀ a ∈ xs, depth a ≤ n := fun a ha => hl a (List.mem_cons_of_mem _ ha)
    rcases ht with ht | ht
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      exact (List.mem_append.mp hy).elim (hs y) (fun h => (hd x v hv y h).trans hx)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
      rcases List.mem_cons.mp hy with rfl | h
      · exact hx
      exact ih hs v hv y h

private theorem earlier_high {v : List (Term s)} {n : ℕ} (hv : Earlier s n v)
    (h : ℤ) (L : ℕ) (hs : ¬ s * L < h) : Earlier s n (high h L hs v) := by
  induction v with
  | nil => simp [Earlier, high]
  | cons x xs ih =>
    have hi := ih (fun t ht => hv t (List.mem_cons_of_mem _ ht))
    rw [high]
    split
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hv x (List.mem_cons_self ..)
      exact hi _ ht
    · exact hi

private theorem step_good {d : Table s} (hd : Good d) : Good (step d) := by
  rintro (_|⟨tag,L,f⟩)
  · simp [step, Earlier]
  intro x hx y hy
  have hv := earlier_derive hd (depth_le f)
  rw [depth]
  rw [step] at hx
  dsimp only at hx
  split at hx
  · split at hx
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      exact (hv t ht y hy).trans (Nat.le_succ _)
    simp at hx
  · rename_i hs
    have hb := earlier_high hv (tag / 2) L hs
    split at hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact (hb _ hx _ hy).trans (Nat.le_succ _)
      obtain rfl := List.mem_singleton.mp hx
      obtain rfl := List.mem_singleton.mp hy
      rw [z, depth]
    · obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      exact (earlier_derive hd (hb t ht) u hu y hy).trans (Nat.le_succ _)

private theorem derive_congr {d e : Table s} (xs : List Letter)
    (h : ∀ x ∈ xs, d x = e x) : derive d xs = derive e xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [derive, derive, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem step_congr {d e : Table s} (hd : Good d) (x : Letter)
    (h : ∀ y, depth y < depth x → d y = e y) : step d x = step e x := by
  cases x with
  | initial => rfl
  | aux tag L f =>
    rw [depth] at h
    have hv := earlier_derive hd (depth_le f)
    have eq := derive_congr f.letters (fun y hy => h y (Nat.lt_succ_of_le (depth_le f y hy)))
    simp only [step, ← eq]
    split
    · rfl
    rename_i hs
    split
    · rfl
    unfold deriveTerms
    apply congrArg List.flatten; apply List.map_congr_left
    intro t ht
    have hb := earlier_high hv (tag / 2) L hs
    rw [derive_congr t.coeff (fun y hy => h y (Nat.lt_succ_of_le (hb t ht y hy)))]

def approx (s : ℝ) : ℕ → Table s
  | 0 => fun _ => []
  | n+1 => step (approx s n)

private theorem approx_good (s : ℝ) (n : ℕ) : Good (approx s n) := by
  induction n with
  | zero => simp [Good, Earlier, approx]
  | succ n ih => exact step_good ih

private theorem stable (s : ℝ) (n m : ℕ) (x : Letter)
    (hn : depth x ≤ n) (hm : depth x ≤ m) : approx s (n+1) x = approx s (m+1) x := by
  rw [approx, approx]
  apply step_congr (approx_good s _)
  intro y hy
  cases n with
  | zero => omega
  | succ n =>
    cases m with
    | zero => omega
    | succ m => exact stable s n m y (by omega) (by omega)
termination_by n

def table (s : ℝ) : Table s := fun x => approx s (depth x + 1) x

theorem table_eq (s : ℝ) (x : Letter) : table s x = step (table s) x := by
  rw [table, approx]
  apply step_congr (approx_good s _)
  intro y hy
  cases h : depth x with
  | zero => omega
  | succ n => exact stable s n (depth y) y (by omega) le_rfl

theorem table_initial (s : ℝ) (n : ℕ) :
    table s (.initial n) = [⟨⌈s * n⌉, n, [], Int.le_ceil _⟩] := by
  rw [table_eq, step]

theorem table_upper (h : ℤ) (L : ℕ) (f : Word) (hs : s * L < h) :
    table s (w h L f) = (derive (table s) f.letters).map (Term.up h L hs) := by
  rw [table_eq, w, step]
  simp [show 2 * h / 2 = h by omega, show 2 * h % 2 = 0 by omega, hs]

theorem table_lower (h : ℤ) (L : ℕ) (f : Word) (hs : ¬ s * L < h) :
    table s (w h L f) =
      high h L hs (derive (table s) f.letters) ++ [singleton s (z h L f)] := by
  rw [table_eq, w, step]
  simp [show 2 * h / 2 = h by omega, show 2 * h % 2 = 0 by omega, hs]

theorem table_partner (h : ℤ) (L : ℕ) (f : Word) (hs : ¬ s * L < h) :
    table s (z h L f) = deriveTerms (table s) (high h L hs (derive (table s) f.letters)) := by
  rw [table_eq, z, step]
  simp [show (2*h+1)/2 = h by omega, show (2*h+1)%2 = 1 by omega, hs]

section Weights
variable {F : Type} [Field F]

def weights (i : ℕ) (j : Var) : Fibre F (Radii.s i) :=
  if j.1 = 2*i then value (unit (1,0)) (unit (0,1))
    (c (Radii.s i) (Radii.s i) ∘ symbol (2*i)) (table (Radii.s i) j.2) else 0

theorem weights_le (i : ℕ) (j : Var) : ‖weights (F := F) i j‖ ≤ 1 := by
  unfold weights
  split
  · exact inner_bound (fun _ ↦ const_le _) gauss le_rfl _
  simp

theorem weights_initial (i j n : ℕ) :
    weights (F := F) i (2*j, .initial n) =
      if j = i then term (⌈Radii.s i * n⌉, n) 1 else 0 := by
  simp [weights, table_initial, Term.eval, power_eq]

theorem weights_letter (i j n : ℕ) :
    weights (F := F) i (2*j, .initial n) =
      if i = j then term (⌈Radii.s i * n⌉, n) 1 else 0 := by
  rw [weights_initial]
  by_cases h : i = j
  · subst j; rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem weights_odd (i j : ℕ) (x : Letter) :
    weights (F := F) i (2*j+1, x) = 0 := by
  exact ite_eq_right (show 2*j+1 ≠ 2*i by omega)

def coeffDeriv (i : ℕ) : Residue F →+ Fibre F (Radii.s i) :=
  Rational.diff (c _ _) (weights i)

theorem coeff_bound (i : ℕ) (a : Residue F) : ‖coeffDeriv i a‖ ≤ 1 :=
  diff_bound (σ := Var) (F := F) (K := Fibre F (Radii.s i)) (c _ _)
    (weights i) (fun _ h ↦ const_norm h) (weights_le i) a

theorem coeff_rule (i : ℕ) (x y : Residue F) :
    coeffDeriv i (x*y) =
      c _ _ x * coeffDeriv i y + c _ _ y * coeffDeriv i x :=
  Rational.leibniz _ _ _ _

theorem coeff_symbol (i j : ℕ) (x : Letter) :
    coeffDeriv i (symbol j x : Residue F) = weights i (j,x) :=
  Rational.diff_X _ _ (j,x)

end Weights

section Evaluation
variable {A : Type} [CommRing A] (π T : Aˣ) (X : Letter → A)

theorem eval_singleton (s : ℝ) (x : Letter) :
    (singleton s x).eval π T X = X x := by
  simp [singleton, Term.eval, power]

theorem eval_shift (x : Term s) (ys : List (Term s)) :
    value π T X (ys.map (times x)) = power π T x.d x.m * value π T X ys := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.map_cons, value_cons, ih, value_cons, mul_add]
    simp only [Term.eval, times, Nat.cast_add, power_add, mul_assoc]

theorem eval_upper (h : ℤ) (L : ℕ) (f : Word) (hs : s * L < h) :
    value π T X (table s (w h L f)) =
      power π T h L * value π T X (derive (table s) f.letters) := by
  rw [table_upper h L f hs, value_up]

theorem eval_lower (h : ℤ) (L : ℕ) (f : Word) (hs : ¬ s * L < h) :
    value π T X (table s (w h L f)) =
      value π T X (high h L hs (derive (table s) f.letters)) + X (z h L f) := by
  rw [table_lower h L f hs, value_append, value_cons, value_nil, add_zero, eval_singleton]

variable (D : A →+ A)
    (rule : ∀ x y, D (x*y) = x * D y + y * D x)
    (hp : ∀ d m, D (power π T d m) = 0)
    (hx : ∀ x, D (X x) = value π T X (table s x))

include rule in
private theorem one_zero : D 1 = 0 := by
  have h := rule 1 1
  simp only [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

include rule hx in
theorem deriv_letters (l : List Letter) :
    D (l.map X).prod = value π T X (derive (table s) l) := by
  induction l with
  | nil => exact one_zero D rule
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, rule, ih, hx, derive, value_append, value_mul]
    have H := value_mul π T X [x] (derive (table s) xs)
    simp only [List.singleton_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one] at H
    rw [H, add_comm]

include rule hx hp in
theorem deriv_terms (xs : List (Term s)) :
    D (value π T X xs) = value π T X (deriveTerms (table s) xs) := by
  induction xs with
  | nil => exact map_zero _
  | cons x xs ih =>
    rw [value_cons, map_add, ih, deriveTerms, deriveTerms, List.flatMap_cons, value_append,
      eval_shift, Term.eval, rule, hp, mul_zero, add_zero, deriv_letters π T X D rule hx]

variable [CharP A 2]

include rule in
private theorem prod_zero {x y : A} (h : D (D x) = 0) (h' : D (D y) = 0) :
    D (D (x*y)) = 0 := by
  rw [rule, map_add, rule, rule, h, h', mul_zero, mul_zero, zero_add, zero_add, mul_comm (D y)]
  exact (two_mul _).symm.trans (by rw [show (2:A) = 0 by
    simpa using CharP.cast_eq_zero A 2, zero_mul])

include rule in
private theorem letters_zero (l : List Letter)
    (h : ∀ x ∈ l, D (D (X x)) = 0) : D (D (l.map X).prod) = 0 := by
  induction l with
  | nil => simp [one_zero D rule]
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons]
    exact prod_zero D rule (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

include rule hp in
private theorem terms_zero (v : List (Term s))
    (h : ∀ t ∈ v, ∀ x ∈ t.coeff, D (D (X x)) = 0) :
    D (D (value π T X v)) = 0 := by
  induction v with
  | nil => simp
  | cons x xs ih =>
    rw [value_cons, map_add, map_add, ih (fun t ht => h t (List.mem_cons_of_mem _ ht)),
      add_zero, Term.eval]
    exact prod_zero D rule (by rw [hp, map_zero])
      (letters_zero X D rule _ (h x (List.mem_cons_self ..)))

private theorem table_good (s : ℝ) : Good (table s) := by
  intro x
  exact approx_good s _ x

include rule hp hx in
/-- Square-zero on the actual independent letters. In the lower correction,
the second differentiation of the shifted high part reduces only to earlier
letters, so the two prescriptions can be checked at the same depth. -/
theorem square_letter (x : Letter) : D (D (X x)) = 0 := by
  have ih (y : Letter) (hy : depth y < depth x) : D (D (X y)) = 0 :=
    square_letter y
  rw [hx]
  cases x with
  | initial n =>
    rw [table_initial, value_cons, value_nil, add_zero, Term.eval, List.map_nil,
      List.prod_nil, mul_one, hp]
  | aux tag L f =>
    rw [depth] at ih
    let h := tag / 2
    by_cases hs : s * L < h
    · by_cases he : tag % 2 = 0
      · have hw : Letter.aux tag L f = w h L f := by unfold w h; congr 1; omega
        rw [hw, eval_upper π T X h L f hs, rule, hp, mul_zero, add_zero,
          ← deriv_letters π T X D rule hx, letters_zero X D rule f.letters
            (fun y hy => ih y (Nat.lt_succ_of_le (depth_le f y hy))), mul_zero]
      · rw [table_eq, step]
        simp [h] at hs
        simp [hs, he]
    · let B := high h L hs (derive (table s) f.letters)
      have hz : D (X (z h L f)) = D (value π T X B) := by
        rw [hx, table_partner h L f hs, deriv_terms π T X D rule hp hx]
      by_cases he : tag % 2 = 0
      · have hw : Letter.aux tag L f = w h L f := by unfold w h; congr 1; omega
        rw [hw, eval_lower π T X h L f hs, map_add, hz]
        change D (value π T X B) + D (value π T X B) = 0
        rw [← two_mul, show (2:A) = 0 by simpa using CharP.cast_eq_zero A 2, zero_mul]
      · have htag : Letter.aux tag L f = z h L f := by unfold z h; congr 1; omega
        rw [htag, ← hx, hz]
        have hearly := earlier_high (earlier_derive (table_good s) (depth_le f)) h L hs
        exact terms_zero π T X D rule hp B fun t ht y hy =>
          ih y (Nat.lt_succ_of_le (hearly t ht y hy))
termination_by depth x
end Evaluation

section Estimates
variable {A : Type} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]
    {π T : Aˣ} {X : Letter → A} {u : ℝ}

theorem lower_estimate (hX : ∀ x, ‖X x‖ ≤ 1) (hu : GaussBound π T u)
    {b : ℝ} (hub : u ≤ b) (hsb : s ≤ b) (h : ℤ) (L : ℕ)
    (hs : (h : ℝ) < s * L) (f : Word) :
    ‖value π T X (derive (table s) f.letters) -
      power π T h L * value π T X (table s (w h L f))‖ ≤ Real.exp (b * L - h) := by
  rw [eval_lower π T X h L f (not_lt_of_ge hs.le), mul_add, ← sub_sub, value_high]
  apply norm_diff_le
  · apply value_bound hX hu
    intro x hx
    have hm : x.m < L := of_decide_eq_true (List.mem_filter.mp hx).2
    have hu' := mul_le_mul_of_nonneg_right hub (Nat.cast_nonneg x.m)
    have hs' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm.le : (x.m : ℝ) ≤ L)
      (sub_nonneg.mpr hsb)
    linarith [x.bound]
  · apply shift_bound hX hu
    push_cast
    exact sub_le_sub (mul_le_mul_of_nonneg_right hub (Nat.cast_nonneg _)) le_rfl

/-- Left correction with inverse monomial shift. -/
theorem left_estimate (hX : ∀ x, ‖X x‖ ≤ 1) (hu : GaussBound π T u)
    {a : ℝ} (hau : a ≤ u) (has : a ≤ s) (h : ℤ) (L : ℕ) (hs : s * L < h)
    (f : Word) :
    ‖f.eval X - power π T (-h) (-L) * X (w h L f)‖ ≤ Real.exp (h - a * L) ∧
    value π T X (derive (table s) f.letters) -
      power π T (-h) (-L) * value π T X (table s (w h L f)) = 0 := by
  refine ⟨norm_diff_le ((Correction.coeff_bound hX f.letters).trans ?_)
    (shift_bound hX hu _ _ _ ?_), ?_⟩
  · exact Real.one_le_exp_iff.mpr (sub_nonneg.mpr
      ((mul_le_mul_of_nonneg_right has (Nat.cast_nonneg _)).trans hs.le))
  · push_cast; linarith [mul_le_mul_of_nonneg_right hau (Nat.cast_nonneg L)]
  · rw [eval_upper π T X h L f hs, ← mul_assoc, mul_comm (power π T (-h) _),
      power_cancel, one_mul, sub_self]

/-- Right correction with the partner letter retained in the derivative.
Both bounds are independent of the length and multiplicities of the word. -/
theorem right_estimate (hX : ∀ x, ‖X x‖ ≤ 1) (hu : GaussBound π T u)
    {b : ℝ} (hub : u ≤ b) (hsb : s ≤ b) (h : ℤ) (L : ℕ) (hs : (h : ℝ) < s * L)
    (f : Word) :
    ‖f.eval X - power π T h L * X (w h L f)‖ ≤ Real.exp (b * L - h) ∧
    ‖value π T X (derive (table s) f.letters) -
      power π T h L * value π T X (table s (w h L f))‖ ≤ Real.exp (b * L - h) := by
  refine ⟨norm_diff_le ((Correction.coeff_bound hX f.letters).trans ?_)
    (shift_bound hX hu _ _ _ ?_), lower_estimate hX hu hub hsb h L hs f⟩
  · exact Real.one_le_exp_iff.mpr (sub_nonneg.mpr
      (hs.le.trans (mul_le_mul_of_nonneg_right hsb (Nat.cast_nonneg _))))
  · push_cast
    exact sub_le_sub (mul_le_mul_of_nonneg_right hub (Nat.cast_nonneg _)) le_rfl

end Estimates

section Inner
variable {F : Type} [Field F]

def inner (i : ℕ) : Fibre F (Radii.s i) →+ Fibre F (Radii.s i) :=
  D (coeffDeriv i) le_rfl le_rfl (coeff_bound i)

theorem inner_rule (i : ℕ) (x y : Fibre F (Radii.s i)) :
    inner i (x*y) = x * inner i y + y * inner i x := by
  rw [inner, D_rule _ _ _ _ (coeff_rule i), ev_self, ev_self, mul_comm _ y]

theorem inner_const (i : ℕ) (x : Residue F) :
    inner i (c _ _ x) = coeffDeriv i x := by
  change D _ _ _ _ (term 0 x) = _
  rw [D_term, term_one, one_mul]

theorem inner_power (i : ℕ) (d m : ℤ) :
    inner (F := F) i (power (unit (1,0)) (unit (0,1)) d m) = 0 := by
  have h := coeff_rule i (1 : Residue F) 1
  simp only [one_mul, map_one] at h
  have he := add_left_cancel (h.symm.trans (add_zero _).symm)
  rw [power_eq, inner, D_term, he, mul_zero]

theorem inner_symbol (i : ℕ) (x : Letter) :
    inner (F := F) i (c _ _ (symbol (2*i) x)) =
      value (unit (1,0)) (unit (0,1)) (c _ _ ∘ symbol (2*i)) (table (Radii.s i) x) := by
  rw [inner_const, coeff_symbol, weights, ite_eq_left rfl]

variable [CharP F 2]

private theorem fibre_char (F : Type) [Field F] [CharP F 2] (t : ℝ) :
    CharP (Fibre F t) 2 := by
  have : Nontrivial (Fibre F t) := NormOneClass.nontrivial
  exact charP_of_injective_ringHom (c (k := Residue F) t t).injective 2

/-- The analytic derivative kills its own assigned weights on every variable. -/
theorem inner_weights (i : ℕ) (j : Var) :
    inner (F := F) i (weights i j) = 0 := by
  let := fibre_char F (Radii.s i)
  rcases j with ⟨j, x⟩
  by_cases h : j = 2*i
  · subst j
    have he := square_letter (unit (1,0)) (unit (0,1)) (c _ _ ∘ symbol (2*i))
      (inner (F := F) i) (inner_rule i) (inner_power i) (inner_symbol i) x
    simpa only [Function.comp_apply, inner_const, coeff_symbol] using he
  · simp [weights, h]

private theorem second_product (i : ℕ) (x y : Fibre F (Radii.s i)) :
    inner i (inner i (x*y)) = x * inner i (inner i y) + y * inner i (inner i x) := by
  let := fibre_char F (Radii.s i)
  rw [inner_rule, map_add, inner_rule, inner_rule, add_add_add_comm,
    mul_comm (inner i y), ← two_mul, show (2 : Fibre F (Radii.s i)) = 0 by
      simpa using CharP.cast_eq_zero (Fibre F (Radii.s i)) 2, zero_mul, add_zero]

private theorem inner_poly (i : ℕ) (x : MvPolynomial Var F) :
    inner i (coeffDeriv i (algebraMap _ (Residue F) x)) = 0 := by
  induction x using MvPolynomial.induction_on with
  | C a => rw [coeffDeriv, Rational.diff_C, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]
  | mul_X x j hx =>
    rw [map_mul, ← inner_const, map_mul, second_product, inner_const, inner_const,
      hx, coeffDeriv, Rational.diff_X, inner_weights, mul_zero, mul_zero, add_zero]

theorem inner_coeff (i : ℕ) (a : Residue F) : inner i (coeffDeriv i a) = 0 := by
  let g := algebraMap (MvPolynomial Var F) (Residue F)
  obtain ⟨x,y,hy,h⟩ := IsFractionRing.div_surjective (MvPolynomial Var F) a
  have hgy : g y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hy)
  have e : a * g y = g x := by rw [← h]; exact div_mul_cancel₀ _ hgy
  have he := inner_poly i x
  change inner i (coeffDeriv i (g x)) = 0 at he
  rw [← e, ← inner_const, map_mul, second_product, inner_const, inner_const,
    show inner i (coeffDeriv i (g y)) = 0 from inner_poly i y, mul_zero, zero_add] at he
  exact ((Ne.isUnit hgy).map (c (Radii.s i) (Radii.s i))).mul_right_eq_zero.mp he

open UniformSpace in
/-- The recursion gives a square-zero derivation on the complete Gauss fibre. -/
theorem inner_square (i : ℕ) (x : Fibre F (Radii.s i)) : inner i (inner i x) = 0 := by
  have hc : Continuous (inner (F := F) i) := D_cont ..
  refine Completion.induction_on x (isClosed_eq (hc.comp hc) continuous_const) ?_
  intro y
  induction y using poly_induction with
  | hz => simp
  | ha a b ha hb =>
    rw [Completion.coe_add, map_add, map_add, ha, hb, add_zero]
  | hm j a =>
    change inner i (inner i (term j a)) = 0
    rw [term_const, second_product, inner_const, inner_coeff]
    have h := inner_power (F := F) i j.1 j.2
    rw [power_eq] at h
    rw [show inner (F := F) i (term j 1) = 0 from h, map_zero, mul_zero, mul_zero, add_zero]

end Inner
end ScottishThirty.Annulus.Paired
end
