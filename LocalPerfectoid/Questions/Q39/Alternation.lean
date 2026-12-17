module

public import LocalPerfectoid.Questions.Q39.Cech

/-! # Alternation on actual chart fractions

A swap acts on the ambient localization by the canonical restriction. In
characteristic two the equation on the diagonal is imposed independently. -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts
open IsLocalization
variable {R α β : Type*} [CommRing R] {k m n : ℕ} (f : α → R)

/-- An adjacent transposition, including a swap of equal labels. -/
inductive Adj : {j : ℕ} → (Fin j → α) → (Fin j → α) → Prop where
  | swap {j : ℕ} (a b : α) (v : Fin j → α) :
      Adj (Fin.cons a (Fin.cons b v)) (Fin.cons b (Fin.cons a v))
  | later {j : ℕ} (a : α) {t u : Fin j → α} (h : Adj t u) :
      Adj (Fin.cons a t) (Fin.cons a u)

theorem cons_den (a : α) (t : Fin k → α) :
    den f (Fin.cons a t) = f a * den f t := by
  simp [den, Fin.prod_univ_succ]

theorem same_den {t u : Fin k → α} (h : Adj t u) : den f t = den f u := by
  induction h with
  | swap => simp only [cons_den, mul_left_comm]
  | later _ _ ih => rw [cons_den, cons_den, ih]

theorem adj_iff (x : Cochains R α k) :
    Alternates x ↔ ∀ t u, Adj t u → (t = u → x t = 0) ∧ x t = -x u := by
  induction k with
  | zero => exact ⟨fun _ _ _ h ↦ (by cases h), fun _ ↦ trivial⟩
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨?_, fun _ ↦ trivial⟩
      intro _ _ _ h
      cases h with | later _ h => cases h
    | succ k =>
      constructor
      · intro hx t u h
        rw [Alternates] at hx
        cases h with
        | swap a b v =>
          refine ⟨fun e ↦ ?_, congrFun (hx.2.2 a b) v⟩
          have hab : a = b := by simpa using congrFun e 0
          subst b
          exact congrFun (hx.2.1 a) v
        | later a h =>
          obtain ⟨hz, he⟩ := (ih _).mp (hx.1 a) _ _ h
          exact ⟨fun e ↦ hz (by funext i; simpa using congrFun e i.succ), he⟩
      intro h
      rw [Alternates]
      refine ⟨fun a ↦ (ih _).mpr ?_, fun a ↦ ?_, fun a b ↦ ?_⟩
      · intro t u htu
        have H := h _ _ (Adj.later a htu)
        exact ⟨fun e ↦ H.1 (e ▸ rfl), H.2⟩
      · funext t
        exact (h _ _ (Adj.swap a a t)).1 rfl
      · funext t
        exact (h _ _ (Adj.swap a b t)).2

def relabel {t u : Fin k → α} (h : Adj t u) : Loc f u →+* Loc f t :=
  Away.lift _ (Away.isUnit_of_dvd (den f t) (S := Loc f t)
    (dvd_of_eq (same_den f h).symm))

def Alternating (z : Sections f k) :=
  ∀ t u (h : Adj t u), (t = u → z t = 0) ∧ z t = -relabel f h (z u)

theorem relabel_spec {t u : Fin k → α} (h : Adj t u) (m : ℕ) (x : Cochains R α k) :
    algebraMap R (Loc f t) (den f t) ^ m * relabel f h (fraction f m x u) =
      algebraMap R (Loc f t) (x u) := by
  have e := congrArg (relabel f h) (spec f m x u)
  unfold relabel at *
  rw [map_mul, map_pow, Away.lift_eq, Away.lift_eq] at e
  rw [congrArg (algebraMap R (Loc f t)) (same_den f h)]
  exact e

theorem alternating_fraction (m : ℕ) {x : Cochains R α k} (hx : Alternates x) :
    Alternating f (fraction f m x) := by
  intro t u h
  obtain ⟨hz, he⟩ := (adj_iff x).mp hx _ _ h
  constructor
  · intro e
    simp [fraction, hz e]
  apply (Away.algebraMap_pow_isUnit (S := Loc f t) (den f t) m).mul_left_cancel
  rw [spec, mul_neg, relabel_spec, he, map_neg]

private theorem clear_all {ι : Type*} [Finite ι] (d a b : ι → R)
    (h : ∀ i, algebraMap R (Localization.Away (d i)) (a i) = algebraMap R _ (b i)) :
    ∃ m, ∀ n ≥ m, ∀ i, d i ^ n * a i = d i ^ n * b i := by
  choose l hl using fun i ↦ Away.exists_of_eq (d i) (h i)
  obtain ⟨m, hm⟩ := common l
  refine ⟨m, fun n hn i ↦ ?_⟩
  have he := congrArg (d i ^ (n - l i) * ·) (hl i)
  simpa only [← mul_assoc, ← pow_add, Nat.sub_add_cancel ((hm i).trans hn)] using he

/-- A single increase of exponent makes every swap and every diagonal
relation hold in R, including in the presence of torsion. -/
theorem clear_alternation [Finite α] {x : Cochains R α k}
    (hx : Alternating f (fraction f m x)) : ∃ n, Alternates (raiseBy f n k x) := by
  let P := {p : (Fin k → α) × (Fin k → α) // Adj p.1 p.2}
  let D := {t : Fin k → α // Adj t t}
  obtain ⟨a, ha⟩ := clear_all (fun p : P ↦ den f p.val.1) (fun p ↦ x p.val.1)
    (fun p ↦ -x p.val.2) (by
      intro p
      rw [← spec f m x p.val.1, (hx _ _ p.property).2, mul_neg, relabel_spec, map_neg])
  obtain ⟨b, hb⟩ := clear_all (fun t : D ↦ den f t.val) (fun t ↦ x t.val)
    (fun _ ↦ 0) (by
      intro t
      rw [← spec f m x t.val, (hx _ _ t.property).1 rfl, mul_zero, map_zero])
  refine ⟨max a b, (adj_iff _).mpr ?_⟩
  intro t u h
  rw [raise_apply, raise_apply, ← same_den f h]
  constructor
  · rintro rfl
    simpa only [mul_zero] using hb _ (le_max_right a b) ⟨t, h⟩
  · simpa only [mul_neg] using ha _ (le_max_left a b) ⟨(t, u), h⟩

theorem alternating_iff [Finite α] (z : Sections f k) :
    Regular f z ∧ Alternating f z ↔ ∃ m, ∃ x ∈ terms f m k, fraction f m x = z := by
  constructor
  · rintro ⟨hz, ha⟩
    obtain ⟨m, x, hx, rfl⟩ := (regular_iff f z).mp hz
    obtain ⟨n, hn⟩ := clear_alternation f ha
    exact ⟨m + n, _, ⟨hn, raise_integral f hx n⟩, raise_fraction f m n x⟩
  rintro ⟨m, x, hx, rfl⟩
  exact ⟨regular_fraction f hx.2, alternating_fraction f m hx.1⟩

end ScottishThirtyNine.Charts
end
