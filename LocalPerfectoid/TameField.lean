module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Ring.Finite
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Topology.Algebra.Field

@[expose] public section

open Polynomial IntermediateField

/-!
# The completed tame field in equal positive characteristic

We take the explicit Puiseux description, adjoining the algebraic constants
and the roots of the parameter of order prime to the characteristic, then
passing to the topological closure. We control the value group by reducing
each rational expression to one denominator before taking the closure.
-/

namespace ScottishBookTame

noncomputable section

variable {K : Type*} [NormedField K]
variable (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The algebraic constants inside K. -/
def constants (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K] [CharP K p] :
    Subfield K :=
  letI : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
  (algebraicClosure (ZMod p) K).toSubfield

/-- The rational function subfield with all prime-to-p denominators. -/
def tameRat (t : K) : Subfield K :=
  Subfield.closure {x : K | x ∈ constants p K ∨
    ∃ e : ℕ, 0 < e ∧ e.Coprime p ∧ x ^ e = t}

/-- The completion of the tame Puiseux field inside K. -/
def tame (t : K) : Subfield K := (tameRat p t).topologicalClosure

theorem tame_closed (t : K) : IsClosed (tame p t : Set K) :=
  (tameRat p t).isClosed_topologicalClosure

theorem mem_tame (t : K) : t ∈ tame p t :=
  (tameRat p t).le_topologicalClosure (Subfield.subset_closure
    (show t ∈ {x : K | x ∈ constants p K ∨ ∃ e : ℕ, 0 < e ∧ e.Coprime p ∧ x ^ e = t}
      from Or.inr ⟨1, Nat.one_pos, Nat.coprime_one_left _, pow_one _⟩))

theorem finite_order_constant {x : K} (hx : x ∈ constants p K) (h : x ≠ 0) :
    IsOfFinOrder x := by
  let : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
  have hx' : IsIntegral (ZMod p) x := hx
  let L := adjoin (ZMod p) ({x} : Set K)
  let : FiniteDimensional (ZMod p) L := adjoin.finiteDimensional hx'
  let : Finite L := Module.finite_of_finite (ZMod p)
  let a : L := ⟨x, mem_adjoin_simple_self _ _⟩
  have ha : a ≠ 0 := fun h' => h (congrArg Subtype.val h')
  have ho : IsOfFinOrder a := isOfFinOrder_iff_isUnit.mpr (isUnit_iff_ne_zero.mpr ha)
  exact L.subtype.toMonoidHom.isOfFinOrder ho

theorem norm_constant {x : K} (hx : x ∈ constants p K) (h : x ≠ 0) :
    ‖x‖ = 1 := (finite_order_constant p hx h).norm_eq_one

/-- Any algebraically closed subfield contains the entire constant field. -/
theorem constants_le (H : Subfield K) [IsAlgClosed H] : constants p K ≤ H := by
  intro x hx
  by_cases h : x = 0
  · exact h.symm ▸ H.zero_mem
  obtain ⟨e, he, hpow⟩ := (finite_order_constant p hx h).exists_pow_eq_one
  have ha : x ∈ algebraicClosure H K :=
    mem_algebraicClosure_iff'.mpr (IsIntegral.of_pow he (hpow.symm ▸ isIntegral_one))
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure H K),
    IntermediateField.mem_bot] at ha
  obtain ⟨y, rfl⟩ := ha
  exact y.property

theorem mem_constants_of_root_unity {x : K} {e : ℕ} (he : 0 < e) (hx : x ^ e = 1) :
    x ∈ constants p K := by
  let : Algebra (ZMod p) K := (ZMod.castHom (dvd_refl p) K).toAlgebra
  change IsIntegral (ZMod p) x
  exact IsIntegral.of_pow he (hx.symm ▸ isIntegral_one)

theorem mem_adjoin_constant (u : K) {x : K} (hx : x ∈ constants p K) :
    x ∈ adjoin (constants p K) ({u} : Set K) :=
  IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : constants p K)

variable [IsUltrametricDist K]

/-- A polynomial in a topologically nilpotent parameter over the constants
has norm equal to the norm of one of its monomials. -/
theorem norm_poly_constant (u : K) (hu : 0 < ‖u‖) (hu' : ‖u‖ < 1)
    (P : (constants p K)[X]) (hP : P ≠ 0) :
    ∃ i : ℕ, i ∈ P.support ∧ ‖aeval u P‖ = ‖u‖ ^ i := by
  let f := fun i => (P.coeff i : K) * u ^ i
  have eval_eq : aeval u P = ∑ i ∈ P.support, f i := by
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
    rfl
  have val : ∀ i ∈ P.support, ‖f i‖ = ‖u‖ ^ i := by
    intro i hi
    have hn : (P.coeff i : K) ≠ 0 := fun h => (mem_support_iff.mp hi) (Subtype.ext h)
    simp only [f, norm_mul, norm_pow, norm_constant p (P.coeff i).property hn, one_mul]
  have hp : Set.Pairwise (P.support : Set ℕ) (fun i j => ‖f i‖ ≠ ‖f j‖) := by
    intro i hi j hj hij
    rw [val i hi, val j hj]
    exact (pow_right_strictAnti₀ hu hu').injective.ne hij
  have hne := support_nonempty.mpr hP
  obtain ⟨i, hi, hi'⟩ := Finset.exists_mem_eq_sup' hne (fun i => ‖f i‖)
  exact ⟨i, hi, by rw [eval_eq, IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne hne hp,
    hi', val i hi]⟩

variable (H : Subfield K)

/-- Rational expressions in tame roots over a larger coefficient field. -/
def tameRatOver (p : ℕ) (H : Subfield K) (t : K) : Subfield K :=
  Subfield.closure {x : K | x ∈ H ∨ ∃ e : ℕ, 0 < e ∧ e.Coprime p ∧ x ^ e = t}

omit [IsUltrametricDist K] in
theorem tameRat_le (hH : constants p K ≤ H) (t : K) :
    tameRat p t ≤ tameRatOver p H t := by
  apply Subfield.closure_mono
  intro x hx
  exact Or.imp_left (fun h => hH h) hx

omit [IsUltrametricDist K] in
private theorem adjoin_root_le (hH : constants p K ≤ H) {e f : ℕ} (he : 0 < e)
    {t u w : K} (ht : t ≠ 0) (hu : u ^ e = t) (hw : w ^ (f * e) = t) :
    adjoin H ({u} : Set K) ≤ adjoin H ({w} : Set K) := by
  rw [adjoin_le_iff, Set.singleton_subset_iff, SetLike.mem_coe]
  have hne : w ^ f ≠ 0 := fun h => ht (by rw [← hw, pow_mul, h, zero_pow he.ne'])
  have hc : u / w ^ f ∈ H := by
    apply hH
    apply mem_constants_of_root_unity p he
    rw [div_pow, hu, ← pow_mul, hw, div_self ht]
  have hm : u / w ^ f ∈ adjoin H ({w} : Set K) :=
    IntermediateField.algebraMap_mem _ (⟨_, hc⟩ : H)
  simpa only [div_mul_cancel₀ _ hne] using mul_mem hm (pow_mem (mem_adjoin_simple_self H w) f)

variable [IsAlgClosed K]

private def stage (p : ℕ) (H : Subfield K) (t z : K) : Prop :=
  ∃ e : ℕ, 0 < e ∧ e.Coprime p ∧ ∃ u : K, u ^ e = t ∧
    z ∈ adjoin H ({u} : Set K)

omit [IsUltrametricDist K] in
private theorem common_stage (hH : constants p K ≤ H) {t x y : K} (ht : t ≠ 0)
    (hx : stage p H t x) (hy : stage p H t y) :
    ∃ e : ℕ, 0 < e ∧ e.Coprime p ∧ ∃ u : K, u ^ e = t ∧
      x ∈ adjoin H ({u} : Set K) ∧ y ∈ adjoin H ({u} : Set K) := by
  obtain ⟨e, he, hp, u, hu, hx⟩ := hx
  obtain ⟨f, hf, hq, v, hv, hy⟩ := hy
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq t (Nat.mul_pos he hf)
  exact ⟨e * f, Nat.mul_pos he hf, hp.mul_left hq, w, hw,
    adjoin_root_le p H hH (f := f) he ht hu (by rw [Nat.mul_comm, hw]) hx,
    adjoin_root_le p H hH hf ht hv hw hy⟩

omit [IsUltrametricDist K] in
/-- A finite rational expression in tame roots uses a single denominator. -/
theorem tameRatOver_stage (hH : constants p K ≤ H) {t x : K} (ht : t ≠ 0)
    (hx : x ∈ tameRatOver p H t) :
    ∃ e : ℕ, 0 < e ∧ e.Coprime p ∧ ∃ u : K, u ^ e = t ∧
      x ∈ adjoin H ({u} : Set K) := by
  refine Subfield.closure_induction (motive := fun z _ => stage p H t z)
    ?_ ?_ ?_ ?_ ?_ ?_ hx
  · rintro x (h | ⟨e, he, hp, ht'⟩)
    · exact ⟨1, Nat.one_pos, Nat.coprime_one_left _, t, pow_one _,
        IntermediateField.algebraMap_mem _ (⟨_, h⟩ : H)⟩
    · exact ⟨e, he, hp, x, ht', mem_adjoin_simple_self _ _⟩
  · exact ⟨1, Nat.one_pos, Nat.coprime_one_left _, t, pow_one _, one_mem _⟩
  · intro a b _ _ ha hb
    obtain ⟨e, he, hp, u, hu, ha, hb⟩ := common_stage p H hH ht ha hb
    exact ⟨e, he, hp, u, hu, add_mem ha hb⟩
  · rintro a _ ⟨e, he, hp, u, hu, ha⟩
    exact ⟨e, he, hp, u, hu, neg_mem ha⟩
  · rintro a _ ⟨e, he, hp, u, hu, ha⟩
    exact ⟨e, he, hp, u, hu, inv_mem ha⟩
  · intro a b _ _ ha hb
    obtain ⟨e, he, hp, u, hu, ha, hb⟩ := common_stage p H hH ht ha hb
    exact ⟨e, he, hp, u, hu, mul_mem ha hb⟩

omit [IsUltrametricDist K] in
theorem tameRat_stage {t x : K} (ht : t ≠ 0) (hx : x ∈ tameRat p t) :
    ∃ e : ℕ, 0 < e ∧ e.Coprime p ∧ ∃ u : K, u ^ e = t ∧
      x ∈ adjoin (constants p K) ({u} : Set K) :=
  tameRatOver_stage p (constants p K) le_rfl ht hx

/-- A nonzero element of the completed tame field has the same norm as
a quotient of monomials in a single root of order prime to p. -/
theorem norm_tame (t : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1) {z : K}
    (hz : z ∈ tame p t) (hz' : z ≠ 0) :
    ∃ e : ℕ, 0 < e ∧ e.Coprime p ∧ ∃ u : K, u ^ e = t ∧
      ∃ i j : ℕ, ‖z‖ = ‖u‖ ^ i / ‖u‖ ^ j := by
  have hzc : z ∈ closure (tameRat p t : Set K) := hz
  obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.mp hzc _ (norm_pos_iff.mpr hz')
  rw [dist_eq_norm, sub_eq_add_neg] at hd
  have hn : ‖z‖ = ‖x‖ := by
    simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max
      (hd.trans_le (le_max_left _ ‖-x‖))
  have hxn : x ≠ 0 := norm_pos_iff.mp (hn ▸ norm_pos_iff.mpr hz')
  obtain ⟨e, he, hp, u, hu, hx⟩ := tameRat_stage p (norm_pos_iff.mp ht) hx
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr fun h => ht.ne'
    (by rw [← hu, h, zero_pow he.ne', norm_zero])
  have hu1 : ‖u‖ < 1 := (pow_lt_one_iff_of_nonneg hu0.le he.ne').mp (by rwa [← norm_pow, hu])
  obtain ⟨P, Q, hPQ⟩ := (mem_adjoin_simple_iff _ _).mp hx
  rw [hPQ] at hxn
  obtain ⟨hP, hQ⟩ := div_ne_zero_iff.mp hxn
  obtain ⟨i, _, hi⟩ := norm_poly_constant p u hu0 hu1 P (fun h => hP (by rw [h, map_zero]))
  obtain ⟨j, _, hj⟩ := norm_poly_constant p u hu0 hu1 Q (fun h => hQ (by rw [h, map_zero]))
  exact ⟨e, he, hp, u, hu, i, j, by rw [hn, hPQ, norm_div, hi, hj]⟩

theorem norm_tame_zpow (t : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1) {z : K}
    (hz : z ∈ tame p t) (hz' : z ≠ 0) :
    ∃ e : ℕ, e.Coprime p ∧ ∃ m : ℤ, ‖z‖ ^ e = ‖t‖ ^ m := by
  obtain ⟨e, he, hc, u, hu, i, j, hval⟩ := norm_tame p t ht ht' hz hz'
  refine ⟨e, hc, (i : ℤ) - j, ?_⟩
  rw [hval, div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm i, Nat.mul_comm j, pow_mul,
    pow_mul, ← norm_pow, hu, zpow_sub₀ ht.ne', zpow_natCast, zpow_natCast]

/-- Completion of the tame field cannot acquire the norm of a p-th root. -/
theorem tame_norm_ne (t : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1) {z : K}
    (hz : z ∈ tame p t) : ‖z‖ ^ p ≠ ‖t‖ := by
  intro h
  have hp : p.Prime := Fact.out
  have hz' : z ≠ 0 := fun h' => ht.ne (by rw [← h, h', norm_zero, zero_pow hp.ne_zero])
  obtain ⟨e, he, hc, u, hu, i, j, hval⟩ := norm_tame p t ht ht' hz hz'
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr fun h' => ht.ne'
    (by rw [← hu, h', zero_pow he.ne', norm_zero])
  have hu1 : ‖u‖ < 1 := (pow_lt_one_iff_of_nonneg hu0.le he.ne').mp (by rwa [← norm_pow, hu])
  rw [hval, div_pow, ← pow_mul, ← pow_mul, div_eq_iff (pow_pos hu0 _).ne',
    ← hu, norm_pow, ← pow_add, pow_right_inj₀ hu0 hu1.ne] at h
  apply hp.dvd_iff_not_coprime.mp _ hc.symm
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_left p j)).mpr (h ▸ Nat.dvd_mul_left p i)


end

end ScottishBookTame
