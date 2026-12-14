module

public import LocalPerfectoid.Shared.Blocks
public import LocalPerfectoid.Shared.OuterLift

/-!
# A single shift for each block on an outer chart

Choose lower bounds for the two pole exponents in a finite expansion. One
integer shift of the X exponent and one of the Y exponent now work for every
term of a given X,Y,Z block. The resulting multiplier has norm one, so even
cancellation within a block costs nothing.
-/

@[expose] public section
namespace LocalPerfectoid.Sparse

variable {p : ℕ} [Fact p.Prime] {F : Type*} [NontriviallyNormedField F]

omit [Fact p.Prime] in
theorem Mem.raise {i m m' d : ℚ} (h : Mem p m i d) (hm : InGrid p m') (hle : m ≤ m') :
    Mem p m' i d := by
  have hn : 0 ≤ m'-m := sub_nonneg.mpr hle
  have hz : InGrid p 0 := by simpa using InGrid.of_nat p 0
  simpa only [sub_add_cancel, zero_add] using
    (Mem.cone (hm.sub h.grid.1) hz (neg_nonpos.mpr hn) hn).add h

omit [NontriviallyNormedField F] in
theorem lower_bound_grid (p : ℕ) (l : List (Term F)) (f : Term F → ℚ) :
    ∃ r : ℚ, InGrid p r ∧ ∀ a ∈ l, r ≤ f a := by
  induction l with
  | nil => exact ⟨_, InGrid.of_nat p 0, by simp⟩
  | cons a l ih =>
    obtain ⟨r,hr,h⟩ := ih
    obtain ⟨n, hn⟩ := exists_nat_gt (-f a)
    refine ⟨min r (-(n:ℚ)), ?_, ?_⟩
    · rcases min_choice r (-(n:ℚ)) with h1|h1 <;> rw [h1]
      · exact hr
      · exact (InGrid.of_nat p n).neg
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (min_le_right _ _).trans (neg_le.mp hn.le)
      · exact (min_le_left _ _).trans (h _ hb)

namespace Coords
variable (A : Coords F p)

/-- Every block can be moved into the sparse polynomial ring by two
integral shifts, with signs prescribed by the chart. -/
theorem simultaneous_shift (s t : Bool) (l : List (Term F)) (hl : ∀ u ∈ l, A.good true u)
    (i j d : ℚ) :
    ∃ a b : ℕ, ∃ y ∈ A.polynomials, ((block i j d l).map A.value).sum =
      y * A.X.val (if s then 1 else -1) ^ a * A.Y.val (if t then 1 else -1) ^ b := by
  let L := block i j d l
  have hall : ∀ u ∈ L, A.good true u ∧ u.i = i ∧ u.j = j ∧ u.d = d := by
    intro u hu
    obtain ⟨h,hw⟩ := List.mem_filter.mp hu
    exact ⟨hl u h, of_decide_eq_true hw⟩
  change ∃ a b : ℕ, ∃ y ∈ A.polynomials, (L.map A.value).sum = _
  by_cases he : L = []
  · exact ⟨0,0,0,A.polynomials.zero_mem, by simp [he]⟩
  obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ he
  obtain ⟨⟨⟨_, _, _, hi, hj, hd⟩, _⟩, ei, ej, ed⟩ := hall u hu
  rw [ei] at hi
  rw [ej] at hj
  rw [ed] at hd
  rcases eq_or_lt_of_le hd.nonnegative with hz | hd'
  · refine ⟨0,0,(L.map A.value).sum, ?_, by simp⟩
    exact ⟨L, fun x hx => (hall x hx).1.2.2 ((hall x hx).2.2.2.trans hz.symm), rfl⟩
  obtain ⟨m, hm, hml⟩ := lower_bound_grid p L Term.m
  obtain ⟨n, hn, hnl⟩ := lower_bound_grid p L Term.n
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨a,ha⟩ := integral_shift hp hd hd' hm hi s 0
  obtain ⟨b,hb⟩ := integral_shift hp hd hd' hn hj t 0
  simp only [Nat.cast_zero, sub_zero] at ha hb
  let σ : ℚ := if s then 1 else -1
  let τ : ℚ := if t then 1 else -1
  let X := A.X.val σ ^ a
  let Y := A.Y.val τ ^ b
  let move : Term F → Term F := fun v => ⟨v.c,v.m,v.n,i-a*σ,j-b*τ,d⟩
  have ok : ∀ v ∈ L, A.allowed (move v) := by
    intro v hv
    obtain ⟨hc, hm', hn', _⟩ := (hall v hv).1.1
    exact ⟨hc, ha.raise hm' (hml v hv), hb.raise hn' (hnl v hv)⟩
  refine ⟨a,b,((L.map move).map A.value).sum, ?_, ?_⟩
  · refine ⟨L.map move, ?_, rfl⟩
    intro v hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact ok w hw
  · have eq : ∀ v ∈ L, A.value v = A.value (move v) * X * Y := by
      intro v hv
      obtain ⟨_, hvi, hvj, hvd⟩ := hall v hv
      dsimp only [move,value,coeff,X,Y,σ,τ]
      rw [hvi, hvj, hvd, ← A.X.sub_mul_signed_pow hi a s, ← A.Y.sub_mul_signed_pow hj b t]
      ac_rfl
    change (L.map A.value).sum = ((L.map move).map A.value).sum * X * Y
    suffices hall : ∀ L : List (Term F), (∀ v ∈ L, A.value v = A.value (move v) * X * Y) →
        (L.map A.value).sum = ((L.map move).map A.value).sum * X * Y from hall L eq
    intro l
    induction l with
    | nil => simp
    | cons v l ih =>
      intro h
      simp only [List.map_cons, List.sum_cons, add_mul]
      rw [h v (List.mem_cons_self ..), ih (fun w hw => h w (List.mem_cons_of_mem _ hw))]

theorem shift_bounded_block (M : A.Model) (s t : Bool) (l : List (Term F))
    (hl : ∀ u ∈ l, A.good true u) (hball : ‖(l.map A.value).sum‖ ≤ 1) (i j d : ℚ) :
    ∃ y ∈ A.polynomials, ‖y‖ ≤ 1 ∧ ∃ a b : ℕ,
      ((block i j d l).map A.value).sum * A.P.val 1 ^ a * A.Q.val 1 ^ b =
        y * (A.P.val 1 * A.X.val (if s then 1 else -1)) ^ a *
          (A.Q.val 1 * A.Y.val (if t then 1 else -1)) ^ b := by
  obtain ⟨a,b,y,hy,he⟩ := A.simultaneous_shift s t l hl i j d
  refine ⟨y,hy,?_,a,b,?_⟩
  · have h := (A.norm_block M l (fun v hv => (hl v hv).1) i j d).trans hball
    rw [he, norm_mul, norm_mul, norm_pow, norm_pow, M.norms.X _ (sign_grid p s),
      M.norms.Y _ (sign_grid p t), one_pow, one_pow, mul_one, mul_one] at h
    exact h
  · rw [he,mul_pow,mul_pow]
    ac_rfl

end Coords
end LocalPerfectoid.Sparse
