module

public import LocalPerfectoid.Questions.Q16.ProObstruction

/-! # Interpolation from closed supports

Suppose a test X maps into the probe corresponding to T, and every
subset of T meeting each S in I in only finitely many elements is finite.
A family of values on X which is a section over every closed probe in I
comes from one global section. We extend from the remainder, then sum
corrections on the isolated fibres. The orthogonality hypothesis gives
convergence of this sum in the original topology.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Etale

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.AdicSpace
open TauCeti.Perfectoid CategoryTheory ScottishSixteen.ProfiniteChart Set Filter
open scoped Topology Classical

variable {p : ℕ} [Fact p.Prime] {X : Aff p}

abbrev stalkIdeal (X : Aff p) (x : X.space.obj) : Ideal X.R := (affPoints X x).val.supp

theorem finite_off_remainder {U : Type} [TopologicalSpace U] (q : U → K)
    (hq : Continuous q) (Z : Set U) (hc : IsCompact Z)
    (h : ∀ z ∈ Z, q z ∉ piece ∅) : (pt ⁻¹' (q '' Z)).Finite := by
  have hd : IsDiscrete (q '' Z) := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    rintro _ ⟨x, hx, rfl⟩
    have hn : ∃ n, pt n = q x := by
      by_contra hn
      exact h x hx fun n he ↦ (hn ⟨n, he⟩).elim
    obtain ⟨n, hn⟩ := hn
    exact ⟨{q x}, hn ▸ pt_open n, inter_eq_left.mpr (singleton_subset_iff.mpr ⟨x, hx, rfl⟩)⟩
  exact ((hc.image hq).finite hd).preimage pt_injective.injOn

theorem small_of_congr {x : X.space.obj} {a b : X.R}
    (h : a - b ∈ stalkIdeal X x) (hb : (affPoints X x).val.toValuativeRel.vle b 1) :
    (affPoints X x).val.toValuativeRel.vle a 1 := by
  unfold stalkIdeal at h
  rw [supp_eq_valuation_supp, Valuation.mem_supp_iff] at h
  rw [← valuation_le_iff, map_one] at hb ⊢
  have he := (affPoints X x).val.valuation.map_add (a - b) b
  rw [sub_add_cancel, h] at he
  exact he.trans (max_le zero_le_one hb)

theorem small_of_vanish {x : X.space.obj} (a : X.R) (h : a ∈ stalkIdeal X x) :
    (affPoints X x).val.toValuativeRel.vle a 1 := by
  unfold stalkIdeal at h
  rw [supp_eq_valuation_supp, Valuation.mem_supp_iff] at h
  rw [← valuation_le_iff, h, map_one]
  exact zero_le_one

theorem plus_of_small (a : X.R)
    (h : ∀ x : X.space.obj, (affPoints X x).val.toValuativeRel.vle a 1) :
    a ∈ X.integral.plus := by
  apply X.integral.isRingOfIntegralElements.mem_of_forall_vle_one
  intro v hv
  obtain ⟨x, hx⟩ := (affPoints X).surjective ⟨v, hv⟩
  have hh := h x
  rw [hx] at hh
  exact hh

variable (p) (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [CharP F p] [IsPerfectoidField p F] (q : X ⟶ profinite p F K)

def mask (n : ℕ) : X.R := pullRing q (chi F (show IsClopen ({pt n} : Set K) from
  ⟨isClosed_singleton, pt_open n⟩))

theorem mask_eq (n : ℕ) (x : X.space.obj) :
    mask p F q n - (if pt n = coord p F q x then 1 else 0) ∈ stalkIdeal X x := by
  let U := ({pt n} : Set K)
  have hu : IsClopen U := ⟨isClosed_singleton, pt_open n⟩
  have he : ∀ a : C(K, F), pullRing q a ∈ stalkIdeal X x ↔ a (coord p F q x) = 0 := by
    intro a
    unfold stalkIdeal
    rw [← pullRing_supp q x a]
    have hh : affPoints _ (ptMap q x) = point (coord p F q x) := by
      apply (affPoints (profinite p F K)).symm.injective
      erw [Homeomorph.symm_apply_apply]
      exact ((points F p K).apply_symm_apply _).symm
    rw [hh]
    exact point_mem_supp _ _
  split
  · rename_i h
    have e := (he (chi F hu - 1)).mpr (by
      rw [sub_apply, chi_apply, ← h, ite_eq_left (show pt n ∈ U from rfl)]
      exact sub_self _)
    erw [map_sub, map_one] at e
    exact e
  · rename_i h
    rw [sub_zero]
    exact (he (chi F hu)).mpr (by
      rw [chi_apply, ite_eq_right (show coord p F q x ∉ U from Ne.symm h)])

/-- The correction at the `n`-th isolated point, changing the value `a` there to `b n`. -/
def correction (a : X.R) (b : ℕ → X.R) (n : ℕ) : X.R := mask p F q n * (b n - a)

theorem correction_mem (a : X.R) (b : ℕ → X.R) {n : ℕ} {x : X.space.obj}
    (hx : pt n ≠ coord p F q x) : correction p F q a b n ∈ stalkIdeal X x := by
  have he := mask_eq p F q n x
  rw [ite_eq_right hx, sub_zero] at he
  exact Ideal.mul_mem_right _ _ he

theorem correction_sub_mem (a : X.R) {b : ℕ → X.R} {f : X.space.obj → X.R}
    (hb : ∀ n x, coord p F q x ∈ piece {n} → b n - f x ∈ stalkIdeal X x)
    {n : ℕ} {x : X.space.obj} (hx : pt n = coord p F q x) :
    correction p F q a b n - (f x - a) ∈ stalkIdeal X x := by
  have he := mask_eq p F q n x
  rw [ite_eq_left hx] at he
  have hh := Ideal.mul_mem_right (b n - a) _ he
  have hg := hb n x (by rw [← hx]; exact pt_piece.mpr rfl)
  unfold correction
  convert (stalkIdeal X x).add_mem hh hg using 1
  ring

variable {I : Sys} {T : Set ℕ}

/-- The corrections tend to zero, since `f` is interpolated on every piece in the support ideal. -/
theorem summable_correction (hT : T ∈ orth (orth I))
    (hq : ∀ x, coord p F q x ∈ piece T) {f : X.space.obj → X.R}
    (hf : ∀ S ∈ I, ∃ a : X.R, ∀ x, coord p F q x ∈ piece S → a - f x ∈ stalkIdeal X x)
    {a : X.R} (ha : ∀ x, coord p F q x ∈ piece ∅ → a - f x ∈ stalkIdeal X x) {b : ℕ → X.R}
    (hb : ∀ n x, coord p F q x ∈ piece {n} → b n - f x ∈ stalkIdeal X x) :
    Summable (correction p F q a b) := by
  have : IsUniform X.R := IsPerfectoidTateRing.isUniform p
  have : CompactSpace X.space.obj := (affPoints X).symm.compactSpace
  let Q : X.space.obj → K := coord p F q
  have hc : Continuous Q :=
    (points F p K).symm.continuous.comp ((Perf.forget p).map q).hom.base.hom.continuous
  let d := correction p F q a b
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  intro U hU
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := X.R)
  obtain ⟨m, hm⟩ := (IsUniform.isBounded_powerBoundedSubring (A := X.R)).exists_pow_mul_subset
    hπ.isTopologicallyNilpotent hU
  let w := (hπ.isUnit.pow m).unit
  let B := {n | (↑w⁻¹ : X.R) * d n ∉ X.integral.plus}
  have bad (n : ℕ) (hn : n ∈ B) :
      ∃ x : X.space.obj, pt n = coord p F q x ∧
        ¬ (affPoints X x).val.toValuativeRel.vle ((↑w⁻¹ : X.R) * d n) 1 := by
    by_contra! e
    apply hn
    apply plus_of_small
    intro x
    by_cases hx : pt n = coord p F q x
    · exact e x hx
    · exact small_of_vanish _ (Ideal.mul_mem_left _ _ (correction_mem p F q a b hx))
  have ho : B ∈ orth I := by
    intro S hS
    obtain ⟨c, hc'⟩ := hf S hS
    let z := (↑w⁻¹ : X.R) * (c - a)
    let V := {x : X.space.obj | (affPoints X x).val.toValuativeRel.vle z 1}
    have hv : IsOpen V :=
      ((isTopologicalBasis_spaRationalFamily _).isOpen
        (setOf_vle_one_mem_spaRationalFamily X.integral.plus z)).preimage (affPoints X).continuous
    have hfin := finite_off_remainder _ hc (Q ⁻¹' piece S ∩ Vᶜ)
      (((piece_closed S).preimage hc).inter hv.isClosed_compl).isCompact (by
        intro x hx he
        exact hx.2 (small_of_vanish z (Ideal.mul_mem_left _ _ (by
          convert (stalkIdeal X x).sub_mem (hc' _ hx.1) (ha _ he) using 1
          ring))))
    apply hfin.subset
    rintro n ⟨h₁, h₂⟩
    obtain ⟨x, hx, hu⟩ := bad n h₂
    have hx' : coord p F q x ∈ piece S := by rw [← hx]; exact pt_piece.mpr h₁
    refine ⟨x, ⟨hx', fun he ↦ hu (small_of_congr ?_ he)⟩, hx.symm⟩
    unfold z
    rw [← mul_sub]
    apply Ideal.mul_mem_left
    convert (stalkIdeal X x).sub_mem (correction_sub_mem p F q a hb hx) (hc' x hx') using 1
    ring
  change d ⁻¹' U ∈ cofinite
  apply Filter.mem_of_superset (show Bᶜ ∈ cofinite from by
    rw [mem_cofinite, compl_compl]
    apply Set.Finite.subset (hT ho)
    intro n hn
    obtain ⟨x, hx, _⟩ := bad n hn
    exact ⟨hn, hq x n hx⟩)
  intro n hn
  have e := hm (Set.mul_mem_mul (Set.mem_singleton (π ^ m))
    (X.integral.isRingOfIntegralElements.le_powerBoundedSubring
      (show (↑w⁻¹ : X.R) * d n ∈ X.integral.plus from not_not.mp hn)))
  change (w : X.R) * ((↑w⁻¹ : X.R) * d n) ∈ U at e
  simpa using e

/-- A function which is interpolated on every piece in `I` is interpolated on `T`. -/
theorem interpolate (hI : SupportIdeal I) (hT : T ∈ orth (orth I))
    (hq : ∀ x, coord p F q x ∈ piece T) (f : X.space.obj → X.R)
    (hf : ∀ S ∈ I, ∃ a : X.R, ∀ x, coord p F q x ∈ piece S →
      a - f x ∈ stalkIdeal X x) :
    ∃ a : X.R, ∀ x, a - f x ∈ stalkIdeal X x := by
  obtain ⟨a, ha⟩ := hf ∅ (hI.fin finite_empty)
  choose b hb using fun n : ℕ ↦ hf {n} (hI.fin (finite_singleton _))
  let d := correction p F q a b
  have hs : Summable d := summable_correction p F q hT hq hf ha hb
  refine ⟨a + ∑' n, d n, ?_⟩
  intro x
  have hc' : IsClosed ((stalkIdeal X x : Ideal X.R) : Set X.R) :=
    ((mem_spa_iff _ _).mp (affPoints X x).property).1.isClosed_supp
  apply hc'.mem_of_tendsto ((tendsto_const_nhds.add hs.hasSum).sub tendsto_const_nhds)
  by_cases he : ∃ n, pt n = coord p F q x
  · obtain ⟨n, hn⟩ := he
    filter_upwards [eventually_ge_atTop ({n} : Finset ℕ)] with s hs'
    have hm : n ∈ s := hs' (Finset.mem_singleton_self n)
    have ht : ∑ i ∈ s.erase n, d i ∈ stalkIdeal X x :=
      Ideal.sum_mem _ (fun i hi ↦ correction_mem p F q a b (fun he ↦ (Finset.mem_erase.mp hi).1
        (pt_injective (he.trans hn.symm))))
    change a + ∑ i ∈ s, d i - f x ∈ stalkIdeal X x
    rw [← Finset.add_sum_erase _ d hm]
    convert (stalkIdeal X x).add_mem (correction_sub_mem p F q a hb hn) ht using 1
    ring
  · filter_upwards with s
    have ht : ∑ i ∈ s, d i ∈ stalkIdeal X x :=
      Ideal.sum_mem _ (fun i _ ↦ correction_mem p F q a b (fun h ↦ he ⟨i, h⟩))
    change a + ∑ i ∈ s, d i - f x ∈ stalkIdeal X x
    convert (stalkIdeal X x).add_mem (ha x (fun n h ↦ (he ⟨n, h⟩).elim)) ht using 1
    ring

end ScottishSixteen.Support.Perf.Etale
end
