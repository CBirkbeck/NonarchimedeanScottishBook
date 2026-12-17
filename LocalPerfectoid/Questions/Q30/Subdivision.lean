module

public import LocalPerfectoid.Questions.Q30.Radii

/-! # Subdividing an interval by rational cuts outside a finite set -/

@[expose] public section
namespace ScottishThirty.Radii

open Set

/-- The middle third contains a rational cut avoiding every exceptional radius. -/
theorem middle_third {l r : ℝ} (h : l < r) {S : Set ℝ} (hS : S.Finite) :
    ∃ q : ℚ, (2 * l + r) / 3 < q ∧ (q : ℝ) < (l + 2 * r) / 3 ∧ (q : ℝ) ∉ S := by
  obtain ⟨u, hu, hu'⟩ := exists_rat_btwn (show (2 * l + r) / 3 < (l + 2 * r) / 3 by linarith)
  obtain ⟨v, hv, hv'⟩ := exists_rat_btwn hu'
  have huv : u < v := by exact_mod_cast hv
  obtain ⟨q, ⟨hl, hr⟩, hq⟩ := (Ioo_infinite huv).exists_notMem_finite
    (hS.preimage (Rat.cast_injective (α := ℝ)).injOn)
  exact ⟨q, hu.trans (by exact_mod_cast hl), lt_trans (by exact_mod_cast hr) hv', hq⟩

/-- A local property of compact intervals stable under gluing at good rational
cuts holds globally. The local neighbourhoods need only control the endpoints. -/
theorem subdivision {a b : ℝ} (hab : a < b) (P : ℝ → ℝ → Prop) {S : Set ℝ} (hS : S.Finite)
    (nearby : ∀ x ∈ Icc a b, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
      ∀ l ∈ U, ∀ r ∈ U, a ≤ l → l < r → r ≤ b → P l r)
    (join : ∀ {l r : ℝ} (q : ℚ), a ≤ l → l < q → (q : ℝ) < r → r ≤ b → (q : ℝ) ∉ S →
      P l q → P q r → P l r) :
    P a b := by
  choose U ho hx hp using fun x : Icc a b ↦ nearby x.val x.property
  obtain ⟨δ, hδ, hd⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := a) (b := b)) ho
    (fun x h ↦ mem_iUnion.mpr ⟨⟨x, h⟩, hx _⟩)
  have aux (n : ℕ) {l r : ℝ} (ha : a ≤ l) (hlr : l < r) (hb : r ≤ b)
      (h : r - l < δ * (3 / 2) ^ n) : P l r := by
    induction n generalizing l r with
    | zero =>
      rw [pow_zero, mul_one] at h
      obtain ⟨i, hi⟩ := hd l ⟨ha, hlr.le.trans hb⟩
      refine hp i l (hi (Metric.mem_ball_self hδ)) r (hi ?_) ha hlr hb
      rwa [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hlr)]
    | succ n ih =>
      obtain ⟨q, hq, hq', hs⟩ := middle_third hlr hS
      rw [pow_succ, ← mul_assoc] at h
      have h₁ : l < (q : ℝ) := by linarith
      have h₂ : (q : ℝ) < r := by linarith
      exact join q ha h₁ h₂ hb hs (ih ha h₁ (h₂.le.trans hb) (by linarith))
        (ih (ha.trans h₁.le) h₂ hb (by linarith))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((b - a) / δ) (show (1 : ℝ) < 3 / 2 by norm_num)
  exact aux n le_rfl hab le_rfl ((div_lt_iff₀' hδ).mp hn)

open Filter Topology

/-- The left endpoint is rational, and the right endpoint may also be the
limiting radius. Subdivision keeps these endpoint conditions. Near a rational
point one only needs a result on ordinary pieces crossing no threshold. -/
theorem patch_intervals {L R : ℝ} (h : L < R) (hb : R ≤ b)
    (hL : ¬Irrational L) (hR : ¬Irrational R ∨ R = b)
    (P : ∀ {l r : ℝ}, L ≤ l → l < r → r ≤ R → Prop)
    {S : Set ℝ} (hS : S.Finite)
    (ordinary : ∀ {l r} (hl : L ≤ l) (hlr : l < r) (hr : r ≤ R),
      ¬Irrational l → ¬Irrational r → (∀ i, l ≤ s i → r ≤ s i) → P hl hlr hr)
    (special : ∀ {x} (_ : L ≤ x) (_ : x ≤ R), Irrational x →
      ∃ d e : ℝ, x ∈ Ioo d e ∧ ∀ {l r} (hl : L ≤ l) (hlr : l < r) (hr : r ≤ R),
        ¬Irrational l → (¬Irrational r ∨ r = b) → Icc l r ⊆ Ioo d e → P hl hlr hr)
    (join : ∀ {l r} (q : ℚ) (hl : L ≤ l) (hu : l < q) (hv : (q : ℝ) < r) (hr : r ≤ R),
      (q : ℝ) ∉ S → P hl hu (hv.le.trans hr) → P (hl.trans hu.le) hv hr → P hl (hu.trans hv) hr) :
    P le_rfl h le_rfl := by
  let Q (l r : ℝ) := ∀ (hl : L ≤ l) (hlr : l < r) (hr : r ≤ R),
    ¬Irrational l → (¬Irrational r ∨ r = b) → P hl hlr hr
  suffices Q L R from this le_rfl h le_rfl hL hR
  apply subdivision h Q hS
  · intro x hx
    by_cases hi : Irrational x
    · obtain ⟨d, e, hx', hs⟩ := special hx.1 hx.2 hi
      refine ⟨_, isOpen_Ioo, hx', ?_⟩
      intro l hl r hr _ _ _ h₁ h₂ h₃ il ir
      exact hs h₁ h₂ h₃ il ir (fun _ hy ↦ ⟨hl.1.trans_le hy.1, hy.2.trans_lt hr.2⟩)
    have hxb : x < b := (hx.2.trans hb).lt_of_ne (fun he ↦ hi (he.symm ▸ irrational_b))
    have hs (i : ℕ) : x ≠ s i := fun he ↦ hi (he.symm ▸ irrational_s i)
    obtain ⟨U, hU, ho, hxU⟩ := mem_nhds_iff.mp
      ((eventually_lt_nhds hxb).and (locally_constant_free hxb hs))
    refine ⟨U, ho, hxU, ?_⟩
    intro l hl r hr _ _ _ h₁ h₂ h₃ il ir
    refine ordinary h₁ h₂ h₃ il (ir.resolve_right (hU hr).1.ne) ?_
    intro i hli
    rcases (hU hl).2 i with hi'|hi'
    · exact (hli.not_gt hi'.2).elim
    rcases (hU hr).2 i with hj | hj
    · exact (hi'.1.not_gt hj.1).elim
    exact hj.2.le
  · intro l r q hl hu hv hr hq left right _ _ _ il ir
    have iq : ¬Irrational (q : ℝ) := fun hq' ↦ hq' ⟨q, rfl⟩
    exact join q hl hu hv hr hq (left hl hu (hv.le.trans hr) il (.inl iq))
      (right (hl.trans hu.le) hv hr iq ir)

end ScottishThirty.Radii
