module

public import Mathlib.Topology.Algebra.Valued.ValuedField
public import Mathlib.FieldTheory.Perfect
public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Completion
public import TauCeti.RingTheory.Perfectoid.PerfectRing
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# Scottish Book 21. A wildly ramified tower and its residue fields

In characteristic p we verify finite freeness and étaleness for each
polynomial transition and perfectoidness of the completed residue fields of
both towers, given dense generation of the ring by the coordinates.
The field argument works at every rank and includes the zero section.
Constructing the Banach rings and identifying their spaces is separate.
-/

@[expose] public section
namespace ScottishTwentyOne
open Topology Filter
variable {H : Type*} [Field H] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
  {p : ℕ} [hp : Fact p.Prime]

/-- The coefficient of the linear term in the step from level n to level n+1. -/
def coeff {R : Type*} [CommRing R] (p n : ℕ) (s : R) : R := (s ^ (n * (p + 1) ^ n + 1)) ^ p

def Tower {R : Type*} [CommRing R] (p : ℕ) (s : R) (x : ℕ → R) : Prop :=
  ∀ n, x (n + 1) ^ p - coeff p n s * x (n + 1) = x n ^ (p + 1)

variable {s : H} {x : ℕ → H}

omit hp in
/-- Membership in a subfield containing the p-th powers propagates in both directions. -/
theorem coord_iff (L : Subfield H) (hL : ∀ a : H, a ^ p ∈ L) (hs : s ≠ 0)
    (he : Tower p s x) (i : ℕ) : x i ∈ L ↔ x 0 ∈ L := by
  induction i with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    have hc : coeff p n s ∈ L := hL _
    constructor
    · intro h
      by_cases hz : x n = 0
      · rw [hz]
        exact L.zero_mem
      have ha := L.sub_mem (hL (x (n + 1))) (L.mul_mem hc h)
      rw [he n, pow_succ'] at ha
      simpa only [mul_div_cancel_right₀ _ (pow_ne_zero p hz)] using L.div_mem ha (hL (x n))
    · intro h
      have hn : coeff p n s ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hs)
      have ha := L.sub_mem (hL (x (n + 1))) (L.pow_mem h (p + 1))
      rw [← he n, sub_sub_cancel, mul_comm] at ha
      simpa only [mul_div_cancel_right₀ _ hn] using L.div_mem ha hc

/-- Quantitative descent along the tower. Once the scalar is sufficiently small
relative to x₀, each further step buys one power of the scalar in precision. -/
theorem tail_approximation (v : Valuation H Γ) (L : Subfield H) (hL : ∀ a : H, a ^ p ∈ L)
    (hs : s ≠ 0) (hs1 : v s ≤ 1) (he : Tower p s x) (hb : ∀ i, v (x i) ≤ 1)
    {N : ℕ} (hN : v s ^ N ≤ v (x 0)) (m n : ℕ) (hn : N ≤ n) :
    ∃ z ∈ L, v (x n - z) ≤ v s ^ m := by
  have lower (i : ℕ) : v (x 0) ^ ((p + 1) ^ i) ≤ v (x i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ (p + 1), pow_mul]
      refine (pow_le_pow_left₀ zero_le ih (p + 1)).trans ?_
      rw [← map_pow, ← he i]
      apply v.map_sub_le
      · rw [map_pow]
        exact pow_le_of_le_one zero_le (hb _) hp.out.ne_zero
      · rw [map_mul, coeff, map_pow, map_pow]
        exact mul_le_of_le_one_left' (pow_le_one₀ zero_le (pow_le_one₀ zero_le hs1))
  induction m generalizing n with
  | zero => exact ⟨0, L.zero_mem, by rw [sub_zero, pow_zero]; exact hb n⟩
  | succ m ih =>
    obtain ⟨z, hz, hzv⟩ := ih (n + 1) (Nat.le_succ_of_le hn)
    have hbase : (v s ^ n) ^ ((p + 1) ^ n) ≤ v (x n) :=
      (pow_le_pow_left₀ zero_le ((pow_le_pow_of_le_one zero_le hs1 hn).trans hN) _).trans
        (lower n)
    have hx := v.pos_iff.mp ((pow_pos (pow_pos (v.pos_iff.mpr hs) n) _).trans_le hbase)
    have hcoeff : v (coeff p n s) ≤ v (x n ^ p) * v s := by
      rw [coeff, map_pow, map_pow, pow_succ, pow_mul, mul_pow, map_pow]
      exact (mul_le_mul_left (pow_le_pow_left₀ zero_le hbase p) _).trans
        (mul_le_mul_right (pow_le_of_le_one zero_le hs1 hp.out.ne_zero) _)
    let a := x (n + 1) ^ p - coeff p n s * z
    refine ⟨a / (x n) ^ p, L.div_mem (L.sub_mem (hL _) (L.mul_mem (hL _) hz)) (hL _), ?_⟩
    apply (mul_le_mul_iff_left₀ (v.pos_iff.mpr (pow_ne_zero p hx))).mp
    rw [← map_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero p hx), ← pow_succ', ← he n]
    unfold a
    rw [sub_sub_sub_cancel_left, ← mul_sub, map_mul, v.map_sub_swap z]
    exact (mul_le_mul_left hcoeff _).trans
      ((mul_le_mul_right hzv _).trans_eq (by rw [pow_succ']; ac_rfl))

section Complete
variable [Valued H Γ] [CompleteSpace H] [CharP H p]

theorem closed_powers (p : ℕ) [Fact p.Prime] [CharP H p] :
    IsClosed ((frobenius H p).fieldRange : Set H) := by
  have hind : IsInducing (frobenius H p) := by
    rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
    refine le_antisymm (Tendsto.le_comap ?_) ?_
    · have hc : Continuous (frobenius H p) := continuous_pow p
      simpa using hc.tendsto 0
    intro U hU
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hU
    refine mem_comap.mpr ⟨_, Valued.mem_nhds_zero.mpr ⟨γ ^ p, Set.Subset.rfl⟩, ?_⟩
    intro y hy
    apply hγ
    change Valued.v.restrict (y ^ p) < (γ ^ p).val at hy
    rw [map_pow, Units.val_pow_eq_pow_val] at hy
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (Fact.out : p.Prime).ne_zero).mp hy
  exact (AddMonoidHom.isUniformInducing_of_isInducing hind).isComplete_range.isClosed

theorem coords_are_powers (hs : s ≠ 0) (hs1 : Valued.v s ≤ 1)
    (ht : Tendsto (fun n : ℕ ↦ s ^ n) atTop (𝓝 0)) (he : Tower p s x)
    (hb : ∀ i, Valued.v (x i) ≤ 1) (i : ℕ) : x i ∈ (frobenius H p).fieldRange := by
  let L := (frobenius H p).fieldRange
  have hL : ∀ a : H, a ^ p ∈ L := fun a ↦ RingHom.mem_fieldRange.mpr ⟨a, rfl⟩
  rw [coord_iff L hL hs he i]
  by_cases hz : x 0 = 0
  · rw [hz]
    exact L.zero_mem
  have hnb : {y | Valued.v.restrict y < Valued.v.restrict (x 0)} ∈ 𝓝 (0 : H) :=
    Valued.mem_nhds_zero.mpr ⟨Units.mk0 _ ((map_ne_zero _).mpr hz), Set.Subset.rfl⟩
  obtain ⟨N, hN⟩ := (ht.eventually hnb).exists
  have hN' := (Valued.v.restrict_lt_iff.mp hN).le
  rw [map_pow] at hN'
  apply (coord_iff L hL hs he N).mp
  apply (closed_powers (H := H) p).closure_subset
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hU
  obtain ⟨m, hm⟩ := (ht.eventually
    (Valued.mem_nhds_zero.mpr ⟨γ, Set.Subset.rfl⟩)).exists
  obtain ⟨z, hzL, hzv⟩ := tail_approximation Valued.v L hL hs hs1 he hb hN' m N le_rfl
  refine ⟨z, hγ ?_, hzL⟩
  rw [Valued.v.map_sub_swap, ← map_pow] at hzv
  exact (Valued.v.restrict_le_iff.mpr hzv).trans_lt hm

/-- Residue-field theorem, with no bound on the rank of the valuation. -/
theorem perfect_field_of_tower {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    (f : K →+* H) (hs : s ≠ 0) (hs1 : Valued.v s ≤ 1)
    (ht : Tendsto (fun n : ℕ ↦ s ^ n) atTop (𝓝 0)) (he : Tower p s x)
    (hb : ∀ i, Valued.v (x i) ≤ 1)
    (hd : Dense (Subfield.closure (Set.range f ∪ Set.range x) : Set H)) :
    PerfectRing H p := by
  have h : Subfield.closure (Set.range f ∪ Set.range x) ≤ (frobenius H p).fieldRange := by
    apply Subfield.closure_le.mpr
    rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩)
    · obtain ⟨b, hb'⟩ := surjective_frobenius K p a
      exact RingHom.mem_fieldRange.mpr ⟨f b, by rw [frobenius_def, ← map_pow, ← frobenius_def, hb']⟩
    · exact coords_are_powers hs hs1 ht he hb i
  exact PerfectRing.ofSurjective H p fun a ↦ RingHom.mem_fieldRange.mp
    (closure_minimal h (closed_powers p) (hd a))

end Complete
/-- The shorter tower is the pullback of an ordinary tower along t ↦ t^(p+1). -/
def PullbackTower {R : Type*} [CommRing R] (p : ℕ) (s t : R) (x : ℕ → R) : Prop :=
  x 0 = t ^ (p + 1) ∧ ∀ i, x (i + 1) ^ p - s ^ p * x (i + 1) = x i

section Pullback
variable [Valued H Γ] [CompleteSpace H] [CharP H p]

theorem pullback_powers {t : H} (ht : Tendsto (fun n : ℕ ↦ s ^ n) atTop (𝓝 0))
    (he : PullbackTower p s t x) (hb : ∀ i, Valued.v (x i) ≤ 1) :
    t ∈ (frobenius H p).fieldRange ∧ ∀ i, x i ∈ (frobenius H p).fieldRange := by
  let L := (frobenius H p).fieldRange
  have hL : ∀ a : H, a ^ p ∈ L := fun a ↦ RingHom.mem_fieldRange.mpr ⟨a, rfl⟩
  have approx (m n : ℕ) : ∃ z ∈ L, Valued.v (x n - z) ≤ Valued.v (s ^ (p * m)) := by
    induction m generalizing n with
    | zero => exact ⟨0, L.zero_mem, by simpa using hb n⟩
    | succ m ih =>
      obtain ⟨z, hz, hzv⟩ := ih (n + 1)
      refine ⟨x (n + 1) ^ p - s ^ p * z, L.sub_mem (hL _) (L.mul_mem (hL _) hz), ?_⟩
      rw [← he.2 n, sub_sub_sub_cancel_left, ← mul_sub, map_mul, Valued.v.map_sub_swap z,
        Nat.mul_succ, pow_add, map_mul, mul_comm _ (Valued.v (s ^ p))]
      exact mul_le_mul_right hzv _
  have roots (i : ℕ) : x i ∈ L := by
    apply (closed_powers (H := H) p).closure_subset
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds.mp hU
    have hpow := ht.comp (tendsto_atTop_mono (fun n : ℕ ↦ Nat.le_mul_of_pos_left n hp.out.pos)
      tendsto_id)
    obtain ⟨m, hm⟩ := (hpow.eventually (Valued.mem_nhds_zero.mpr ⟨γ, Set.Subset.rfl⟩)).exists
    obtain ⟨z, hz, hzv⟩ := approx m i
    rw [Valued.v.map_sub_swap] at hzv
    exact ⟨z, hγ ((Valued.v.restrict_le_iff.mpr hzv).trans_lt hm), hz⟩
  refine ⟨?_, roots⟩
  by_cases hz : t = 0
  · rw [hz]
    exact L.zero_mem
  have h := L.div_mem (roots 0) (hL t)
  rwa [he.1, pow_succ', mul_div_cancel_right₀ _ (pow_ne_zero p hz)] at h

end Pullback

section Points
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
variable {R : Type*} [CommRing R]

private theorem dense_quotients (v : Spv R) (L : Subfield (residueFieldValuation v).Completion)
    (hc : IsClosed (L : Set (residueFieldValuation v).Completion))
    (h : ∀ a : R, residueFieldCompletionMap v a ∈ L) :
    ∀ a, a ∈ L := by
  intro a
  refine hc.closure_subset (closure_mono ?_ (UniformSpace.Completion.denseRange_coe a))
  rintro _ ⟨x, rfl⟩
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (R ⧸ v.supp)
    (WithVal.equiv (residueFieldValuation v) x)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  have he : algebraMap R (WithVal (residueFieldValuation v)) a /
      algebraMap R (WithVal (residueFieldValuation v)) b = x := by
    apply (WithVal.equiv (residueFieldValuation v)).injective
    rw [map_div₀, WithVal.algebraMap_right_apply, WithVal.algebraMap_right_apply]
    rw [IsScalarTower.algebraMap_eq R (R ⧸ v.supp) v.supp.ResidueField]
    exact hab
  rw [← he]
  change UniformSpace.Completion.coeRingHom (_ / _) ∈ L
  rw [map_div₀]
  have ha := h a
  have hb := h b
  rw [residueFieldCompletionMap_apply] at ha hb
  exact L.div_mem ha hb

variable [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R]

/-- For either construction, the hypotheses concern only the base, coordinates
and topology of the ring. The conclusion is about *all actual adic points*,
including valuations of higher rank, in the original valuation topology. -/
theorem perfectoid_residues {K : Type*} [Field K] [CharP K p] [PerfectRing K p]
    (f : K →+* R) (S : Pair R) {s t : R} {x : ℕ → R} (hs : IsPseudoUniformizer s)
    (hb : ∀ i, x i ∈ S.plus)
    (he : PullbackTower p s t x ∨ (t = x 0 ∧ Tower p s x))
    (hd : Dense (Subring.closure (insert t (Set.range f ∪ Set.range x)) : Set R))
    (v : spa S.plus) :
    letI := (isAnalyticPoint_of_isTateRing v.val).isTateRing_residueFieldCompletion
      ((mem_spa_iff _ _).mp v.property).1
    IsPerfectoidTateRing p (residueFieldValuation v.val).Completion := by
  let H := (residueFieldValuation v.val).Completion
  let g := residueFieldCompletionMap v.val
  have hv := ((mem_spa_iff _ _).mp v.property).1
  let _ := (isAnalyticPoint_of_isTateRing v.val).isTateRing_residueFieldCompletion hv
  have hg : Continuous g := continuous_residueFieldCompletionMap hv
  let _ : CharP H p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    (by simpa only [map_natCast, map_zero] using congrArg (g.comp f) (CharP.cast_eq_zero K p))
  let L := (frobenius H p).fieldRange
  have hc : IsClosed (L : Set H) := closed_powers p
  have hxs (i : ℕ) : Valued.v ((g ∘ x) i) ≤ 1 := by
    rw [Function.comp_apply, valued_residueFieldCompletionMap]
    exact valuation_le_one_of_mem_spa v.property (hb i)
  have ht : IsTopologicallyNilpotent (g s) := hs.isTopologicallyNilpotent.map hg
  have coords : g t ∈ L ∧ ∀ i, g (x i) ∈ L := by
    rcases he with he | ⟨rfl, he⟩
    · apply pullback_powers ht _ hxs
      exact ⟨by rw [Function.comp_apply, he.1, map_pow], fun i ↦ by
        simpa only [Function.comp_apply, map_sub, map_mul, map_pow] using congrArg g (he.2 i)⟩
    · have he' : Tower p (g s) (g ∘ x) := fun i ↦ by
        simpa only [Function.comp_apply, coeff, map_sub, map_mul, map_pow] using congrArg g (he i)
      have h1 : Valued.v (g s) ≤ 1 := by
        rw [valued_residueFieldCompletionMap]
        exact valuation_le_one_of_mem_spa v.property
          (S.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent hs.isTopologicallyNilpotent)
      have hr := coords_are_powers (hs.isUnit.map g).ne_zero h1 ht he' hxs
      exact ⟨hr 0, hr⟩
  apply isPerfectoidTateRing_iff_perfectRing.mpr
  apply PerfectRing.ofSurjective
  have h : Subring.closure (insert t (Set.range f ∪ Set.range x)) ≤ L.toSubring.comap g := by
    apply Subring.closure_le.mpr
    rintro _ (rfl | ⟨a, rfl⟩ | ⟨i, rfl⟩)
    · exact coords.1
    · obtain ⟨b, hb'⟩ := surjective_frobenius K p a
      change g (f a) ∈ L
      exact RingHom.mem_fieldRange.mpr ⟨g (f b), by
        rw [frobenius_def, ← map_pow, ← map_pow, ← frobenius_def, hb']⟩
    · exact coords.2 i
  exact fun a ↦ RingHom.mem_fieldRange.mp (dense_quotients v.val L hc
    (fun b ↦ closure_minimal h (hc.preimage hg) (hd b)) a)

end Points

section Step
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R]

/-- A transition, before analytic completion. For the pullback tower, choose
n = 0 at every step and t = zᵢ. In the second construction take n = i
and t = xᵢ^(p+1). -/
def stepPoly (p n : ℕ) (s t : R) : R[X] :=
  X ^ p - (C (coeff p n s) * X + C t)

omit hp in
theorem root_relation (n : ℕ) (s t : R) :
    let z := AdjoinRoot.root (stepPoly p n s t)
    z ^ p - algebraMap R _ (coeff p n s) * z = algebraMap R _ t := by
  have h := AdjoinRoot.eval₂_root (stepPoly p n s t)
  rw [stepPoly, eval₂_sub, eval₂_pow, eval₂_X, eval₂_add, eval₂_mul, eval₂_C,
    eval₂_X, eval₂_C, sub_eq_zero] at h
  exact sub_eq_iff_eq_add'.mpr h

/-- Each transition has constant rank p and is finite étale. -/
theorem level_finite_etale [Nontrivial R] [CharP R p] (n : ℕ) {s : R} (hs : IsUnit s) (t : R) :
    let A := AdjoinRoot (stepPoly p n s t)
    Module.Finite R A ∧ Module.Free R A ∧ Module.finrank R A = p ∧ Algebra.Etale R A := by
  have hdeg : (C (coeff p n s) * X + C t).degree < ↑p := by
    refine (degree_add_le ..).trans_lt ((max_le (degree_C_mul_X_le _)
      (degree_C_le.trans zero_le_one)).trans_lt ?_)
    exact_mod_cast hp.out.one_lt
  have hm : (stepPoly p n s t).Monic := monic_X_pow_sub hdeg
  let b := AdjoinRoot.powerBasis' hm
  refine ⟨Module.Finite.of_basis b.basis, Module.Free.of_basis b.basis, ?_, ?_⟩
  · rw [b.finrank, AdjoinRoot.powerBasis'_dim]
    apply natDegree_eq_of_degree_eq_some
    rw [stepPoly, degree_sub_eq_left_of_degree_lt, degree_X_pow]
    rwa [degree_X_pow]
  have hu : IsUnit (derivative (stepPoly p n s t)) := by
    rw [stepPoly, derivative_sub, derivative_X_pow, CharP.cast_eq_zero R p, map_zero, zero_mul,
      derivative_add, derivative_mul, derivative_C, derivative_X, derivative_C,
      zero_mul, mul_one, zero_add, add_zero, zero_sub]
    exact (((hs.pow _).pow p).map C).neg
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  let P : StandardEtalePair R := ⟨_, hm, 1, a, 0, 0, by rw [ha, mul_zero, add_zero, pow_zero]⟩
  let e := IsLocalization.atUnit _ (Localization.Away (AdjoinRoot.mk P.f P.g))
    (AdjoinRoot.mk P.f P.g) (by simp [P])
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans (e.restrictScalars R).symm)

end
end Step
end ScottishTwentyOne
