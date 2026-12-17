module

public import LocalPerfectoid.Questions.Q39.Center
public import TauCeti.RingTheory.Huber.Continuous.ValuativeCriterion
public import Mathlib.RingTheory.Adjoin.FG

/-! # Global functions on admissible blowups

In arity one use the closed cochains themselves, before quotienting by
constants. A global function at any admissible stage determines a unique
scalar, integral over the open model. Every integral scalar already occurs
at exponent one on a suitable admissible list.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Global
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Filter Topology

variable {B : Type*} [CommRing B] {R : Subring B} {π : R} {α β : Type}
    (f : α → R)

/-- A section has generic value b if it is represented by numerators
obtained by multiplying b by the corresponding denominator powers. -/
def Represents (z : closed f 1) (b : B) : Prop :=
  ∃ (m : ℕ) (x : Cochains R α 1), fraction f m x = z.val ∧
    ∀ t, (x t : B) = (↑(den f t) : B) ^ m * b

private theorem den_one (t : Fin 1 → α) : den f t = f (t 0) := by
  simp [den]

private theorem span_powers [Fintype α] (hf : Admissible f π) (m : ℕ) :
    ∃ (n : ℕ) (c : α → R), ∑ i, c i * f i ^ m = π ^ n := by
  obtain ⟨n, hn⟩ := hf
  let N := max m ((m - 1) * Fintype.card α + 1)
  have hs : (π ^ n) ^ N ∈ ideal f ^ N := Ideal.pow_mem_pow hn N
  rw [ideal, ← diagonal_reduction f (m := m) (le_max_left _ _)
    (Nat.lt_of_succ_le (le_max_right _ _))] at hs
  refine ⟨n * N, ?_⟩
  rw [pow_mul]
  exact Ideal.mem_span_range_iff_exists_fun.mp (Ideal.mul_le_left hs :
    (π ^ n) ^ N ∈ ideal (fun i ↦ f i ^ m))

private theorem compatible {m : ℕ} {x : Cochains R α 1} (hx : x ∈ cycles f m 1)
    (i : α) (t : Fin 1 → α) :
    f i ^ m * x t = den f t ^ m * x (fun _ ↦ i) := by
  have h := contraction (fun j ↦ f j ^ m) i x
  rw [show differential _ 1 x = 0 from hx.2] at h
  have he := congrFun (sub_eq_zero.mp h.symm) t
  rw [den_one]
  have hcons : Fin.cons i (t ∘ (0 : Fin 1).succAbove) = (fun _ : Fin 1 ↦ i) :=
    funext fun j ↦ by rw [show j = 0 by omega, Fin.cons_zero]
  simpa only [Pi.smul_apply, smul_eq_mul, differential_apply, Fin.sum_univ_succ,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.val_zero,
    pow_zero, one_mul, insertFirst, hcons] using he

theorem represents [Fintype α] (hπ : IsUnit (π : B)) (hf : Admissible f π)
    (z : closed f 1) : ∃ b, Represents f z b := by
  obtain ⟨m, x, hx, he⟩ := (cocycle_iff f z.val).mp
    ⟨z.property.1.1, z.property.1.2, z.property.2⟩
  obtain ⟨n, c, hc⟩ := span_powers f hf m
  let a := ∑ i, c i * x (fun _ ↦ i)
  have ha (t : Fin 1 → α) : π ^ n * x t = den f t ^ m * a := by
    unfold a
    rw [← hc, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_assoc, compatible f hx i t, mul_left_comm]
  have hu := hπ.pow n
  refine ⟨(↑hu.unit⁻¹ : B) * a, m, x, he, fun t ↦ ?_⟩
  apply hu.mul_right_inj.mp
  rw [mul_left_comm _ ((↑(den f t) : B) ^ m), ← mul_assoc _ (↑hu.unit⁻¹ : B),
    hu.mul_val_inv, one_mul]
  exact_mod_cast ha t

private theorem raised {m : ℕ} {x : Cochains R α 1} {b : B}
    (h : ∀ t, (x t : B) = (↑(den f t) : B) ^ m * b) (n : ℕ) (t : Fin 1 → α) :
    (↑(raiseBy f n 1 x t) : B) = (↑(den f t) : B) ^ (m + n) * b := by
  rw [raise_apply, Subring.coe_mul, Subring.coe_pow, h, ← mul_assoc, ← pow_add, add_comm n m]

theorem section_unique {z z' : closed f 1} {b : B} (h : Represents f z b)
    (h' : Represents f z' b) : z = z' := by
  obtain ⟨m, x, hx, he⟩ := h
  obtain ⟨n, y, hy, hg⟩ := h'
  apply Subtype.ext
  rw [← hx, ← hy, ← raise_fraction f m n x, ← raise_fraction f n m y, add_comm n m]
  congr 1
  funext t
  apply Subtype.ext
  rw [raised f he, raised f hg, add_comm]

theorem scalar_unique [Fintype α] (hπ : IsUnit (π : B)) (hf : Admissible f π)
    {z : closed f 1} {b b' : B} (h : Represents f z b) (h' : Represents f z b') : b = b' := by
  obtain ⟨m, x, hx, he⟩ := h
  obtain ⟨n, y, hy, hg⟩ := h'
  have e := hx.trans hy.symm
  rw [← raise_fraction f m n x, ← raise_fraction f n m y, add_comm n m] at e
  obtain ⟨r, hr⟩ := (equal_iff ..).mp e
  obtain ⟨l, c, hc⟩ := span_powers f hf (m + n + r)
  apply (hπ.pow l).mul_right_inj.mp
  have heq : ((↑(∑ i, c i * f i ^ (m + n + r))) : B) = ∑ i, ((c i * f i ^ (m + n + r) : R) : B) :=
    map_sum R.subtype _ _
  rw [← Subring.coe_pow, ← hc, heq, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hz := congrArg R.subtype (congrFun hr (fun _ ↦ i))
  change (↑(raiseBy f r 1 (raiseBy f n 1 x) (fun _ ↦ i)) : B) =
    ↑(raiseBy f r 1 (raiseBy f m 1 y) (fun _ ↦ i)) at hz
  rw [raised f (raised f he n), raised f (raised f hg m), add_comm n m, den_one] at hz
  rw [Subring.coe_mul, Subring.coe_pow, mul_assoc, mul_assoc, hz]

theorem bounded [TopologicalSpace B]
    [Fintype α] [Nonempty α] (hπ : IsUnit (π : B))
    (hf : Admissible f π) {z : closed f 1} {b : B} (h : Represents f z b) :
    ∀ x : spa R, x.val.toValuativeRel.vle b 1 := by
  obtain ⟨m, y, hy, he⟩ := h
  rintro ⟨v, hv⟩
  obtain ⟨hv, hv'⟩ := (mem_spa_iff ..).mp hv
  let x : spa R := ⟨v, (mem_spa_iff ..).mpr ⟨hv, hv'⟩⟩
  obtain ⟨i, hi⟩ := Center.cover f hπ hf x
  let t := fun _ : Fin 1 ↦ i
  have ht : x ∈ Center.domain (ideal f ^ 1) (den f t) := by
    rw [pow_one, den_one]; exact hi
  let u : Center.domain (ideal f ^ 1) (den f t) := ⟨x, ht⟩
  let a : chart f t := ⟨z.val t, z.property.1.1 t⟩
  have hvz := Center.value_le_one (den_mem f t) u a
  have ha : algebraMap R (Loc f t) (den f t) ^ m * a.val = algebraMap R _ (y t) := by
    rw [← spec f m y t, hy]
  have eq := Center.value_eq u ha
  change v.valuation ↑(den f t) ^ m * Center.value u a.val = v.valuation (y t) at eq
  rw [he, map_mul, map_pow] at eq
  apply (valuation_le_iff ..).mp
  rw [map_one, ← mul_left_cancel₀ (pow_ne_zero m ht.1) eq]
  exact hvz

theorem integral [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    [Fintype α] [Nonempty α] (hR : IsOpen (R : Set B)) (hπ : IsUnit (π : B))
    (hf : Admissible f π) {z : closed f 1} {b : B} (h : Represents f z b) :
    IsIntegral R b := by
  apply isIntegral_of_forall_continuous_valuation_le_one hR
  intro v hv hv'
  exact bounded f hπ hf h ⟨v, (mem_spa_iff ..).mpr ⟨hv, hv'⟩⟩

theorem represents_add {z z' : closed f 1} {b b' : B}
    (h : Represents f z b) (h' : Represents f z' b') : Represents f (z + z') (b + b') := by
  obtain ⟨m, x, hx, he⟩ := h
  obtain ⟨n, y, hy, hg⟩ := h'
  refine ⟨m + n, raiseBy f n 1 x + raiseBy f m 1 y, ?_, fun t ↦ ?_⟩
  · change _ = z.val + z'.val
    rw [← hx, ← hy, ← raise_fraction f m n x, ← raise_fraction f n m y, add_comm n m]
    funext t
    simp only [fraction, Pi.add_apply, map_add, mul_add]
  · rw [Pi.add_apply, Subring.coe_add, raised f he, raised f hg, add_comm n m, mul_add]

theorem represents_smul {z : closed f 1} {b : B} (h : Represents f z b) (r : R) :
    Represents f (r • z) (r • b) := by
  obtain ⟨m, x, hx, he⟩ := h
  refine ⟨m, r • x, ?_, fun t ↦ ?_⟩
  · rw [fraction_smul, hx]; rfl
  · rw [Pi.smul_apply, smul_eq_mul, Subring.coe_mul, he, Subring.smul_def, smul_eq_mul,
      mul_left_comm]

def value [Fintype α] (hπ : IsUnit (π : B)) (hf : Admissible f π) :
    closed f 1 →ₗ[R] B where
  toFun z := (represents f hπ hf z).choose
  map_add' z z' := scalar_unique f hπ hf (represents f hπ hf _).choose_spec
    (represents_add f (represents f hπ hf z).choose_spec (represents f hπ hf z').choose_spec)
  map_smul' r z := scalar_unique f hπ hf (represents f hπ hf _).choose_spec
    (represents_smul f (represents f hπ hf z).choose_spec r)

theorem represents_value [Fintype α] (hπ : IsUnit (π : B)) (hf : Admissible f π)
    (z : closed f 1) : Represents f z (value f hπ hf z) :=
  (represents f hπ hf z).choose_spec

theorem represents_restrict [Finite α] [Finite β] (h : β → R) {b : B}
    {z : closed f 1} (hz : Represents f z b) :
    Represents (combine f h) ⟨_, restrict_closed f h z⟩ b := by
  obtain ⟨m, x, hx, he⟩ := hz
  refine ⟨m, productPull f h m m 1 x, ?_, fun t ↦ ?_⟩
  · rw [← restriction_fraction f h (le_refl m) x, hx]
  · have hn : productPull f h m m 1 x t = den h (Prod.snd ∘ t) ^ m * x (Prod.fst ∘ t) := by
      simp only [productPull, pull_apply, Nat.sub_self, pow_zero, one_mul, Finset.prod_pow,
        den, Function.comp_apply]
    rw [hn, Subring.coe_mul, Subring.coe_pow, he, den_product, Subring.coe_mul, mul_pow,
      ← mul_assoc, mul_comm _ ((↑(den f _) : B) ^ m)]

private theorem cycle_of_mul (b : B) (y : α → R)
    (hm : ∀ i, y i ∈ ideal f) (he : ∀ i, (y i : B) = (f i : B) * b) :
    (fun t : Fin 1 → α ↦ y (t 0)) ∈ cycles f 1 1 := by
  refine ⟨⟨by trivial, fun t ↦ ?_⟩, ?_⟩
  · simpa only [one_mul, pow_one] using hm (t 0)
  · apply LinearMap.mem_ker.mpr
    funext t
    rw [differential_apply, Fin.sum_univ_two]
    change (-1 : R) ^ 0 * f (t 0) ^ 1 * y (t 1) + (-1 : R) ^ 1 * f (t 1) ^ 1 * y (t 0) = 0
    apply Subtype.ext
    simp only [pow_one, pow_zero, one_mul, neg_mul, Subring.coe_add, Subring.coe_mul,
      Subring.coe_neg, Subring.coe_zero, he]
    ring

variable [TopologicalSpace B] [IsTopologicalRing B]

/-- Clearing the denominators of a finite generating family of R[b] gives
an admissible ideal on which multiplication by b acts. -/
theorem of_integral (hR : IsOpen (R : Set B)) (hπ : IsPseudoUniformizer (π : B))
    {b : B} (hb : IsIntegral R b) :
    ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (f : α → R), Admissible f π ∧
      ∃ x : cycles f 1 1, Represents f (realize f 1 1 x) b := by
  let M := Algebra.adjoin R ({b} : Set B)
  have hfg : M.toSubmodule.FG := fg_adjoin_of_finite (Set.finite_singleton b)
    (by rintro _ rfl; exact hb)
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  have h : ∀ᶠ N : ℕ in atTop, ∀ i, (π : B) ^ N * s i ∈ R := by
    rw [eventually_all]
    intro i
    have hl : Tendsto (fun N : ℕ ↦ (π : B) ^ N) atTop (𝓝 0) := hπ.isTopologicallyNilpotent
    exact (hl.mul_const (s i)).eventually (hR.mem_nhds (by rw [zero_mul]; exact R.zero_mem))
  obtain ⟨N, hN⟩ := h.exists
  let f : Option (Fin n) → R
    | none => π ^ N
    | some i => ⟨_, hN i⟩
  have clear (x : B) (hx : x ∈ M) :
      ∃ r : R, r ∈ ideal f ∧ (r : B) = (π : B) ^ N * x := by
    change x ∈ M.toSubmodule at hx
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact ⟨f (some i), Ideal.subset_span ⟨some i, rfl⟩, rfl⟩
    | zero => exact ⟨0, Ideal.zero_mem _, by simp⟩
    | add x y _ _ ix iy =>
      obtain ⟨u, hu, eu⟩ := ix
      obtain ⟨v, hv, ev⟩ := iy
      exact ⟨u + v, Ideal.add_mem _ hu hv, by rw [Subring.coe_add, eu, ev, mul_add]⟩
    | smul r x _ ix =>
      obtain ⟨u, hu, eu⟩ := ix
      exact ⟨r * u, Ideal.mul_mem_left _ _ hu, by
        rw [Subring.coe_mul, eu, Subring.smul_def, smul_eq_mul, mul_left_comm]⟩
  have hb' : b ∈ M := Algebra.self_mem_adjoin_singleton R b
  have hy (i) : ∃ r : R, r ∈ ideal f ∧ (r : B) = (f i : B) * b := by
    cases i with
    | none => simpa only [f, Subring.coe_pow] using clear b hb'
    | some i =>
      have hi : s i ∈ M := by
        change s i ∈ M.toSubmodule
        rw [← hs]; exact Submodule.subset_span (Set.mem_range_self i)
      simpa only [f, mul_assoc] using clear _ (M.mul_mem hi hb')
  choose y hm he using hy
  refine ⟨_, inferInstance, inferInstance, f, ⟨N, Ideal.subset_span ⟨none, rfl⟩⟩,
    ⟨_, cycle_of_mul f b y hm he⟩, 1, _, rfl, ?_⟩
  intro t
  rw [pow_one, den_one]
  exact he _

theorem integral_iff [IsHuberRing B] (hR : IsOpen (R : Set B))
    (hπ : IsPseudoUniformizer (π : B)) (b : B) :
    IsIntegral R b ↔ ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (f : α → R),
      Admissible f π ∧ ∃ z : closed f 1, Represents f z b := by
  constructor
  · intro hb
    obtain ⟨ι, hi, hn, g, hg, x, hx⟩ := of_integral hR hπ hb
    exact ⟨ι, hi, hn, g, hg, _, hx⟩
  · rintro ⟨ι, hi, hn, g, hg, z, hz⟩
    exact integral g hR hπ.isUnit hg hz

end ScottishThirtyNine.Charts.Global
end
