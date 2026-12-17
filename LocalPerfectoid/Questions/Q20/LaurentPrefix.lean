module
public import LocalPerfectoid.Questions.Q20.LaurentTransfer
public import LocalPerfectoid.Questions.Q20.ShellSplitting

/-! # Extending a single Laurent splitting over the earlier shells -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open ScottishNine.Laurent Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace
  Polynomial

variable {E F : ℕ → Type} [∀ i, NormedCommRing (E i)] [∀ i, NormedCommRing (F i)]
    (L : ∀ i, E i →+* F i) (R : ∀ i, E (i + 1) →+* F i)
    {i : ℕ} {U : Type} [NormedCommRing U]
    (part : ∀ j, j ≤ i → U →+* E j)
    (hc : ∀ j h x, ‖part j h x‖ ≤ ‖x‖)
    (hm : ∀ j (h : j < i) x, L j (part j h.le x) = R j (part (j + 1) h x))

include hc hm in
theorem extend_prefix {x : U} {y : E (i + 1)} {z : F i} {r : ℝ}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (he : L i (part i le_rfl x) - R i y = z) :
    ∃ a : ∀ j, E j, (∀ j, ‖a j‖ ≤ r) ∧
      (∀ j, i + 1 < j → a j = 0) ∧ (∀ j, j < i → adj L R a j = 0) ∧ adj L R a i = z := by
  let a (j) : E j := if h : j ≤ i then part j h x else if hj : j = i + 1 then hj.symm ▸ y else 0
  have ha (j) (h : j ≤ i) : a j = part j h x := by simp only [a, h, dite_true]
  have hb : a (i + 1) = y := by simp [a]
  have hz (j) (hj : i + 1 < j) : a j = 0 := by
    simp [a, show ¬ j ≤ i by omega, hj.ne']
  refine ⟨a, ?_, hz, ?_, ?_⟩
  · intro j
    rcases le_or_gt j i with hj | hj
    · rw [ha j hj]
      exact (hc _ _ _).trans hx
    rcases eq_or_lt_of_le (show i + 1 ≤ j from hj) with h | h
    · rw [← h, hb]
      exact hy
    rw [hz j h, norm_zero]
    exact (norm_nonneg _).trans hy
  · intro j hj
    change L j (a j) - R j (a (j + 1)) = 0
    rw [ha j hj.le, ha (j + 1) hj, hm j hj, sub_self]
  · change L i (a i) - R i (a (i + 1)) = z
    rw [ha i le_rfl, hb, he]

variable [∀ j, IsTateRing (E j)] [∀ j, CompleteSpace (E j)]
    [∀ j, IsTateRing (F j)] [∀ j, CompleteSpace (F j)] [IsTateRing U] [CompleteSpace U]
    {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

include hc hm hp in
/-- The inside of the standard cut is the next shell. The outside is
the old prefix. Hence the order in the difference is reversed. -/
theorem prefix_split {l : A →+* E (i + 1)} {r : A →+* U}
    (H : StrictCut l r (R i) ((L i).comp (part i le_rfl))) (f : A)
    (hl : IsPowerBounded (l f)) (hr : Outside (r f)) (ho : Overlap f ((R i).comp l))
    (π : A) (hπ : IsTopologicallyNilpotent π) {c : ℝ} (hc₀ : 0 < c) (hc' : c < 1)
    (u : Scale (E (i + 1)) c) (v : Scale U c) (w : Scale (F i) c)
    (hl' : l π = (u.u : E (i + 1))) (hr' : r π = (v.u : U))
      (hs : R i (u.u : E (i + 1)) = (w.u : F i))
    (hE : IsPowMul (‖·‖ : E (i + 1) → ℝ)) (hU : IsPowMul (‖·‖ : U → ℝ))
    (hF : IsPowMul (‖·‖ : F i → ℝ)) (z : F i) :
    ∃ a : ∀ j, E j, (∀ j, ‖a j‖ ≤ (c ^ 3)⁻¹ * ‖z‖) ∧
      (∀ j, i + 1 < j → a j = 0) ∧ (∀ j, j < i → adj L R a j = 0) ∧ adj L R a i = z := by
  obtain ⟨y, x, he, hy, hx⟩ :=
    norm_cut (p := p) H f hl hr ho π hπ hc₀ hc' u v w hl' hr' hs hE hU hF (-z)
  have hn : c⁻¹ ^ 2 * ‖ - z‖ ≤ (c ^ 3)⁻¹ * ‖z‖ := by
    rw [norm_neg, inv_pow, ← one_div, ← one_div (c ^ 3)]
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_of_le_one hc₀.le hc'.le (by decide)))
        (norm_nonneg _)
  refine extend_prefix L R part hc hm (hx.trans hn) (hy.trans hn) ?_
  change R i y - L i (part i le_rfl x) = -z at he
  exact neg_injective (by rw [neg_sub, he])

end ScottishTwenty.Shell
end
