module

public import LocalPerfectoid.Shared.TameField
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

open Polynomial IntermediateField

namespace ScottishBookTame

noncomputable section

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem nil_transcendental (C : Subfield K)
    (hn : ∀ a ∈ C, a ≠ 0 → ‖a‖ = 1)
    (t : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1) : Transcendental C t := by
  rintro ⟨P, hP, h⟩
  let f := fun i => (P.coeff i : K) * t ^ i
  have eval_eq : aeval t P = ∑ i ∈ P.support, f i := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
    rfl
  have val : ∀ i ∈ P.support, ‖f i‖ = ‖t‖ ^ i := by
    intro i hi
    have hn' : (P.coeff i : K) ≠ 0 := fun h => (mem_support_iff.mp hi) (Subtype.ext h)
    simp only [f, norm_mul, norm_pow, hn _ (P.coeff i).property hn', one_mul]
  have hp : Set.Pairwise (P.support : Set ℕ) (fun i j => ‖f i‖ ≠ ‖f j‖) := by
    intro i hi j hj hij
    rw [val i hi, val j hj]
    exact (pow_right_strictAnti₀ ht ht').injective.ne hij
  have hne := support_nonempty.mpr hP
  obtain ⟨i, hi, hi'⟩ := Finset.exists_mem_eq_sup' hne (fun i => ‖f i‖)
  have he := IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne hne hp
  rw [← eval_eq, h, norm_zero, hi', val i hi] at he
  exact (pow_pos ht i).ne he

private theorem no_residue_trivial (C : Subfield K) [IsAlgClosed C]
    (hn : ∀ a ∈ C, a ≠ 0 → ‖a‖ = 1)
    (x : K) (hx : ‖x‖ = 1) (h : ∀ a ∈ C, 1 ≤ ‖x - a‖) :
    ∀ a ∈ (adjoin C ({x} : Set K)).toSubfield, a ≠ 0 → ‖a‖ = 1 := by
  have triv : ∀ P : C[X], aeval x P ≠ 0 → ‖aeval x P‖ = 1 := by
    intro P
    have hp := IsAlgClosed.splits P
    induction hp using Submonoid.closure_induction with
    | mem P hP =>
      rcases hP with (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · rw [aeval_C]
        exact hn _ a.property
      · rw [map_add, aeval_X, aeval_C]
        intro _
        change ‖x + (a : K)‖ = 1
        refine le_antisymm ((IsUltrametricDist.norm_add_le_max _ _).trans ?_) ?_
        · rw [hx]
          exact max_le le_rfl (by
            by_cases ha : (a : K) = 0
            · simp [ha]
            · exact (hn _ a.property ha).le)
        · simpa using h (-(a : K)) (C.neg_mem a.property)
    | one => simp
    | mul P Q _ _ ihP ihQ =>
      rw [map_mul, mul_ne_zero_iff, norm_mul]
      rintro ⟨ha,hb⟩
      rw [ihP ha, ihQ hb, one_mul]
  intro a ha hne
  obtain ⟨P,Q,rfl⟩ := (mem_adjoin_simple_iff C a).mp ha
  obtain ⟨hp,hq⟩ := div_ne_zero_iff.mp hne
  rw [norm_div, triv P hp, triv Q hq, div_one]

omit [IsUltrametricDist K] in
private theorem exchange_pair (C : Subfield K) {t x : K} (hxt : x ≠ t)
    (hx : Transcendental C x)
    (ht : Transcendental (adjoin C ({x} : Set K)) t) :
    Transcendental (adjoin C ({t} : Set K)) x := by
  have hs : AlgebraicIndepOn C id ({x} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set K))).mpr hx
  have hst : AlgebraicIndepOn C id ({t,x} : Set K) := by
    apply hs.insert
    rw [Set.image_id, id_eq]
    exact IntermediateField.transcendental_adjoin_iff.mp ht
  rw [Set.pair_comm] at hst
  have ha := ((AlgebraicIndepOn.insert_iff
    (show x ∉ ({t} : Set K) from hxt)).mp hst).2
  rw [Set.image_id, id_eq] at ha
  exact IntermediateField.transcendental_adjoin_iff.mpr ha

variable (p : ℕ) [Fact p.Prime] [CharP K p]

omit [IsUltrametricDist K] in
private theorem fixed_power {c : K} (hc : c ∈ constants p K) :
    ∃ d : ℕ, 0 < d ∧ c ^ (p^d) = c := by
  let : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
  have hc' : IsIntegral (ZMod p) c := hc
  let L := adjoin (ZMod p) ({c} : Set K)
  let : FiniteDimensional (ZMod p) L := adjoin.finiteDimensional hc'
  let : Finite L := Module.finite_of_finite (ZMod p)
  let : Fintype L := Fintype.ofFinite _
  let a : L := ⟨c, mem_adjoin_simple_self _ _⟩
  refine ⟨Module.finrank (ZMod p) L, Module.finrank_pos, ?_⟩
  have he := FiniteField.pow_card a
  rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card] at he
  exact congrArg Subtype.val he

omit [IsUltrametricDist K] in
/-- Nearby constants are limits of Frobenius powers. -/
theorem constant_mem_closed (L : Subfield K) (hc : IsClosed (L : Set K))
    {x c : K} (hx : x ∈ L) (h : c ∈ constants p K) (hx' : ‖x - c‖ < 1) : c ∈ L := by
  obtain ⟨d, hd, he⟩ := fixed_power p h
  have hpow (n : ℕ) : c ^ (p^(d*n)) = c := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, he]
  change c ∈ (L : Set K)
  rw [← hc.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hx'
  refine ⟨x ^ (p^(d*n)), L.pow_mem hx _, ?_⟩
  rw [dist_comm, dist_eq_norm]
  conv_lhs => rhs; rhs; rw [← hpow n]
  rw [← sub_pow_char_pow, norm_pow]
  have hle : n ≤ p^(d*n) := (Nat.le_mul_of_pos_left n hd).trans
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  exact (pow_le_pow_of_le_one (norm_nonneg _) hx'.le hle).trans_lt hn

/-- Every unit of an algebraic extension over the rational function field has
algebraic residue. Otherwise the residue would give, together with the
parameter, an algebraically independent pair over the constants. -/
private theorem residue_of_algebraic [IsAlgClosed K] (t : K)
    (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1) (x : K)
    (halg : IsAlgebraic (Subfield.closure ({t} : Set K)) x) (hx : ‖x‖ = 1) :
    ∃ c ∈ constants p K, ‖x - c‖ < 1 := by
  let C := constants p K
  let : IsAlgClosed C := by
    let : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
    exact IsAlgClosure.isAlgClosed (ZMod p) (K := algebraicClosure (ZMod p) K)
  by_contra! h
  have hh : Transcendental C x := by
    intro hx'
    have hm := mem_algebraicClosure_iff.mpr hx'
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
      (algebraicClosure C K), IntermediateField.mem_bot] at hm
    obtain ⟨c, rfl⟩ := hm
    have hl := h c c.property
    change 1 ≤ ‖(c : K) - c‖ at hl
    rw [sub_self, norm_zero] at hl
    exact zero_lt_one.not_ge hl
  have hnorm : ∀ a ∈ C, a ≠ 0 → ‖a‖ = 1 := fun _ ha hn => norm_constant p ha hn
  have htx : Transcendental (adjoin C ({x} : Set K)) t :=
    nil_transcendental _ (no_residue_trivial C hnorm x hx h) t ht ht'
  have hxt : x ≠ t := fun e => ht'.ne (e ▸ hx)
  have he := exchange_pair C hxt hh htx
  let A := adjoin C ({t} : Set K)
  have hle : Subfield.closure ({t} : Set K) ≤ A.toSubfield :=
    Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr (mem_adjoin_simple_self C t))
  let i := Subfield.inclusion hle
  exact he (halg.ringHom_of_comp_eq i (RingHom.id K) i.injective rfl)

/-- Closed subfields of the analytic field have their own constant lifts of
all nonzero residue classes. -/
theorem residue_constant [IsAlgClosed K]
    (t : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    (hd : Dense {x : K | IsAlgebraic (Subfield.closure ({t} : Set K)) x})
    (L : Subfield K) (hc : IsClosed (L : Set K)) (x : K) (hx : x ∈ L) (hxn : ‖x‖ = 1) :
    ∃ c ∈ constants p K, c ∈ L ∧ ‖x - c‖ < 1 := by
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hd x) 1 zero_lt_one
  rw [dist_eq_norm, sub_eq_add_neg] at hxy
  have hyn : ‖y‖ = 1 := by
    have he := IsUltrametricDist.norm_eq_of_add_norm_lt_max
      (hxy.trans_le (hxn.symm.le.trans (le_max_left ‖x‖ ‖-y‖)))
    simpa only [norm_neg, hxn] using he.symm
  obtain ⟨c, hc', hyc⟩ := residue_of_algebraic p t ht ht' y hy hyn
  have hxc : ‖x - c‖ < 1 := by
    rw [← sub_add_sub_cancel x y c]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (by rwa [sub_eq_add_neg]) hyc)
  exact ⟨c, hc', constant_mem_closed p L hc hx hc' hxc, hxc⟩

end

end ScottishBookTame
