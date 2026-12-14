module

public import LocalPerfectoid.Shared.Common

/-! # Grouping finite sums by their X, Y, Z exponents -/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.Sparse.Coords
variable {p : ℕ} {F : Type*} [NontriviallyNormedField F] (A : Coords F p)

private theorem split_filter (l : List (Term F)) (f : Term F → Bool) :
    (l.map A.value).sum = ((l.filter f).map A.value).sum +
      ((l.filter fun t => !f t).map A.value).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    cases h : f t <;> simp [h, ih, add_assoc, add_left_comm]

private theorem of_blocks_aux (T : F → Prop) (hz : T 0)
    (ha : ∀ x y, T x → T y → T (x+y)) (n : ℕ) (l : List (Term F))
    (hlen : l.length ≤ n) (h : ∀ i j d, T (((block i j d l).map A.value).sum)) :
    T ((l.map A.value).sum) := by
  induction n generalizing l with
  | zero => simpa [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)] using hz
  | succ n ih =>
    cases l with
    | nil => simpa using hz
    | cons t ts =>
      let f (x : Term F) := decide (x.i = t.i ∧ x.j = t.j ∧ x.d = t.d)
      let rest := (t :: ts).filter fun x => !f x
      rw [A.split_filter (t :: ts) f]
      refine ha _ _ (h t.i t.j t.d) (ih rest ?_ ?_)
      · simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
        have he : rest = ts.filter fun x => !f x := by simp [rest, f]
        rw [he]
        exact (List.length_filter_le _ _).trans hlen
      · intro i j d
        by_cases he : i = t.i ∧ j = t.j ∧ d = t.d
        · obtain ⟨rfl, rfl, rfl⟩ := he
          have hempty : block t.i t.j t.d rest = [] := by
            refine List.filter_eq_nil_iff.mpr ?_
            intro x hx
            have hn := (List.mem_filter.mp hx).2
            change ¬ f x = true
            simpa using hn
          simpa [hempty] using hz
        · have hsame : block i j d rest = block i j d (t :: ts) := by
            unfold rest block
            rw [List.filter_filter]
            apply List.filter_congr
            intro x _
            by_cases hx : x.i = i ∧ x.j = j ∧ x.d = d
            · have nh : ¬ (x.i = t.i ∧ x.j = t.j ∧ x.d = t.d) := by
                simpa [hx.1, hx.2.1, hx.2.2] using he
              have hfalse : f x = false := decide_eq_false nh
              simp [hfalse]
            · simp [hx]
          rw [hsame]
          exact h i j d

/-- An additive property of finite sums can be checked blockwise. -/
theorem of_blocks (T : F → Prop) (hz : T 0) (ha : ∀ x y, T x → T y → T (x+y))
    (l : List (Term F)) (h : ∀ i j d, T (((block i j d l).map A.value).sum)) :
    T ((l.map A.value).sum) :=
  A.of_blocks_aux T hz ha l.length l le_rfl h

/-- Extract the common X,Y,Z monomial of a block. -/
theorem block_value (l : List (Term F)) (i j d : ℚ) :
    ((block i j d l).map A.value).sum =
      ((block i j d l).map A.coeff).sum * A.X.val i * A.Y.val j * A.Z.val d := by
  induction l with
  | nil => simp [block]
  | cons t ts ih =>
    by_cases h : t.i = i ∧ t.j = j ∧ t.d = d
    · have hb : block i j d (t :: ts) = t :: block i j d ts :=
        List.filter_cons_of_pos (decide_eq_true h)
      rw [hb, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih,
        add_mul, add_mul, add_mul]
      simp only [value, h.1, h.2.1, h.2.2]
    · have hb : block i j d (t :: ts) = block i j d ts :=
        List.filter_cons_of_neg (by simpa using h)
      rw [hb, ih]

/-- Every full block has norm at most the norm of the original finite sum. -/
theorem norm_block (M : A.Model) (l : List (Term F)) (hl : ∀ t ∈ l, A.grid t)
    (i j d : ℚ) :
    ‖((block i j d l).map A.value).sum‖ ≤ ‖(l.map A.value).sum‖ := by
  by_cases he : block i j d l = []
  · simp [he]
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ he
  obtain ⟨hm, hs⟩ := List.mem_filter.mp ht
  obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true hs
  obtain ⟨_, _, _, hi, hj, hd⟩ := hl t hm
  rw [A.block_value, norm_mul, norm_mul, norm_mul, M.norms.X _ hi, M.norms.Y _ hj,
    M.norms.Z _ hd.inGrid, mul_one, mul_one, mul_one]
  exact M.gauss.projection l hl _ _ _

/-- The sublist consisting of terms with Z-degree zero. -/
def zeroPart (l : List (Term F)) : List (Term F) :=
  l.filter fun x => decide (x.d = 0)

theorem norm_zeroPart [IsUltrametricDist F] (M : A.Model) (l : List (Term F))
    (hl : ∀ t ∈ l, A.grid t) :
    ‖((zeroPart l).map A.value).sum‖ ≤ ‖(l.map A.value).sum‖ := by
  refine A.of_blocks (fun x => ‖x‖ ≤ ‖(l.map A.value).sum‖) (by simp)
    (fun x y hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy))
    (zeroPart l) ?_
  intro i j d
  by_cases hd : d = 0
  · have he : block i j d (zeroPart l) = block i j d l := by
      unfold zeroPart block
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases hx : x.d = d
      · simp [hx, hd]
      · simp [hx]
    rw [he]
    exact A.norm_block M l hl i j d
  · have he : block i j d (zeroPart l) = [] := by
      refine List.filter_eq_nil_iff.mpr ?_
      intro x hx
      have h₀ : x.d = 0 := of_decide_eq_true (List.mem_filter.mp hx).2
      simp [h₀, Ne.symm hd]
    simp [he]

end LocalPerfectoid.Sparse.Coords

