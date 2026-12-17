module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

/-!
# Problem 39. The algebraic refinement and level arguments

The outer direct limit is taken over refinements. The inner level maps will model
increasing the common denominator in a Čech complex. The analytic comparison and
the finiteness statements that allow application to affinoids are separate inputs.
-/

@[expose] public section

noncomputable section

namespace ScottishThirtyNine

open Module.DirectLimit

variable {R : Type*} [CommRing R]

section Direct

variable {ι : Type*} [Preorder ι] [DecidableEq ι] [IsDirectedOrder ι]
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
  (F : ∀ i j, i ≤ j → H i →ₗ[R] H j) [DirectedSystem H (F · · ·)]

/-- One refinement kills a specified finite set of classes. -/
theorem kill_finset (a : R) (ha : ∀ x : Module.DirectLimit H F, a • x = 0)
    (i : ι) (s : Finset (H i)) :
    ∃ j, ∃ hij : i ≤ j, ∀ x ∈ s, a • F i j hij x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨i, le_rfl, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨j, hj, hkill⟩ := ih
    have hx := ha (of R ι H F i x)
    rw [← map_smul] at hx
    obtain ⟨k, hk, hzero⟩ := of.zero_exact hx
    obtain ⟨l, hjl, hkl⟩ := exists_ge_ge j k
    refine ⟨l, hj.trans hjl, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · rw [← DirectedSystem.map_map' F hk hkl, ← map_smul, ← map_smul, hzero, map_zero]
    · rw [← DirectedSystem.map_map' F hj hjl, ← map_smul, hkill y hy, map_zero]

/-- The same refinement works on the whole source, at the cost of one multiplier
`b` if one only has finite generation up to that multiplier. -/
theorem uniform_refinement (a b : R)
    (ha : ∀ x : Module.DirectLimit H F, a • x = 0) (i : ι)
    (hb : ∃ s : Finset (H i), ∀ x : H i, b • x ∈ Submodule.span R (s : Set (H i))) :
    ∃ j, ∃ hij : i ≤ j, ∀ x, (a * b) • F i j hij x = 0 := by
  obtain ⟨s, hs⟩ := hb
  obtain ⟨j, hij, hkill⟩ := kill_finset F a ha i s
  have hle : Submodule.span R (s : Set (H i)) ≤ LinearMap.ker (a • F i j hij) :=
    Submodule.span_le.mpr fun x hx ↦ LinearMap.mem_ker.mpr (hkill x hx)
  refine ⟨j, hij, fun x ↦ ?_⟩
  have ht := LinearMap.mem_ker.mp (hle (hs x))
  rw [LinearMap.smul_apply, map_smul, ← mul_smul] at ht
  exact ht

omit [DirectedSystem H (F · · ·)] in
/-- No finiteness assumption is required in this direction. -/
theorem kill_colimit [Nonempty ι] (a : R)
    (h : ∀ i, ∃ j, ∃ hij : i ≤ j, ∀ x, a • F i j hij x = 0) :
    ∀ x : Module.DirectLimit H F, a • x = 0 := by
  intro x
  obtain ⟨i, y, rfl⟩ := exists_of x
  obtain ⟨j, hij, hj⟩ := h i
  rw [← of_f (j := j) (hij := hij), ← map_smul, hj, map_zero]

/-- For finite modules this preserves the annihilator exactly. The degree range can
be handled by taking the finite direct sum as the module at each stage. -/
theorem finite_refinement_iff [Nonempty ι] [∀ i, Module.Finite R (H i)] (a : R) :
    (∀ x : Module.DirectLimit H F, a • x = 0) ↔
      ∀ i, ∃ j, ∃ hij : i ≤ j, ∀ x, a • F i j hij x = 0 := by
  refine ⟨fun ha i ↦ ?_, kill_colimit F a⟩
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := H i)
  simpa only [mul_one] using uniform_refinement F a 1 ha i ⟨s, by simp [hs]⟩

end Direct

section Levels

variable {A B C D : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]

/-- Both the kernel and cokernel are annihilated by `c`. -/
def Controlled (c : R) (u : A →ₗ[R] B) : Prop :=
  (∀ x, u x = 0 → c • x = 0) ∧ (∀ y, ∃ x, u x = c • y)

omit [Module R C] [Module R D] in
/-- Transfer an isomorphism across two compatible factorizations of multiplication
by `c`. Allows the comparison maps to be additive only, e.g. after restriction of scalars. -/
theorem controlled_of_factor (c : R) (u : A →ₗ[R] B) (v : C →+ D)
    (α : A →+ C) (β : C →+ A) (γ : B →+ D) (δ : D →+ B)
    (hα : ∀ x, β (α x) = c • x) (hγ : ∀ y, δ (γ y) = c • y)
    (h₁ : ∀ x, v (α x) = γ (u x)) (h₂ : ∀ z, u (β z) = δ (v z))
    (hv : Function.Bijective v) : Controlled c u := by
  constructor
  · intro x hx
    have e : α x = 0 := hv.1 (by rw [h₁, hx, map_zero, map_zero])
    rw [← hα, e, map_zero]
  · intro y
    obtain ⟨z, hz⟩ := hv.2 (γ y)
    exact ⟨β z, by rw [h₂, hz, hγ]⟩

/-- Once all subsequent levels are controlled, so is the map to their direct limit. -/
theorem controlled_to_limit {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
    (u : ∀ i j, i ≤ j → G i →ₗ[R] G j) [DirectedSystem G (u · · ·)]
    (c : R) (m : ℕ) (h : ∀ r (hmr : m ≤ r), Controlled c (u m r hmr)) :
    Controlled c (of R ℕ G u m) := by
  constructor
  · intro x hx
    obtain ⟨r, hr, hrx⟩ := of.zero_exact hx
    exact (h r hr).1 x hrx
  · intro y
    obtain ⟨s, z, rfl⟩ := exists_of y
    obtain ⟨r, hm, hs⟩ := exists_ge_ge m s
    obtain ⟨x, hx⟩ := (h r hm).2 (u s r hs z)
    exact ⟨x, by rw [← of_f (j := r) (hij := hm), hx, map_smul, of_f]⟩

/-- A finite-level test in the quotient is precisely a boundary equation on cycles. -/
theorem quotient_test_iff (a : R) (P : A →ₗ[R] B) (d : D →ₗ[R] B)
    (U : Submodule R A) (h : U ≤ (LinearMap.range d).comap P) :
    (∀ x, a • U.mapQ (LinearMap.range d) P h x = 0) ↔
    (∀ z, ∃ b, d b = a • P z) := by
  constructor
  · intro hkill z
    have hz := hkill (Submodule.Quotient.mk z)
    rw [Submodule.mapQ_apply, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero] at hz
    exact hz
  · intro hsolve x
    obtain ⟨z, rfl⟩ := U.mkQ_surjective x
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact hsolve z

end Levels

section SingleLevel

variable {ι : Type*} [Preorder ι] [DecidableEq ι] [Nonempty ι] [IsDirectedOrder ι]
  {H E : ι → Type*} {V : ι → ι → Type*}
  [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
  [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
  [∀ i j, AddCommGroup (V i j)] [∀ i j, Module R (V i j)]

/-- A single source and target level per refinement suffices. The level on the
target may depend on the source as well, for example through the maximum of the
two stabilization thresholds.

Here `H i` is the cohomology after taking the inner direct limit and `E i`,
`V i j` are the cohomologies at the two specified denominator levels. The
allowed multipliers form any submonoid, e.g. powers of a pseudo-uniformizer or
the integral elements which become units on the generic fibre. -/
theorem single_level_iff
    (F : ∀ i j, i ≤ j → H i →ₗ[R] H j) [DirectedSystem H (F · · ·)]
    (e : ∀ i, E i →ₗ[R] H i) (v : ∀ i j, V i j →ₗ[R] H j)
    (P : ∀ i j, i ≤ j → E i →ₗ[R] V i j)
    (comm : ∀ i j hij x, v i j (P i j hij x) = F i j hij (e i x))
    (S : Submonoid R) (b c : R) (hb : b ∈ S) (hc : c ∈ S)
    (fin : ∀ i, ∃ s : Finset (H i), ∀ x : H i, b • x ∈ Submodule.span R (s : Set (H i)))
    (src : ∀ i, Controlled c (e i)) (tgt : ∀ i j, Controlled c (v i j)) :
    (∃ a ∈ S, ∀ x : Module.DirectLimit H F, a • x = 0) ↔
    (∃ a ∈ S, ∀ i, ∃ j, ∃ hij : i ≤ j, ∀ x, a • P i j hij x = 0) := by
  constructor
  · rintro ⟨a, ha, hkill⟩
    refine ⟨c * (a * b), S.mul_mem hc (S.mul_mem ha hb), fun i ↦ ?_⟩
    obtain ⟨j, hij, hzero⟩ := uniform_refinement F a b hkill i (fin i)
    refine ⟨j, hij, fun x ↦ ?_⟩
    rw [mul_smul]
    apply (tgt i j).1
    rw [map_smul, comm, hzero]
  · rintro ⟨a, ha, htest⟩
    refine ⟨a * c, S.mul_mem ha hc, kill_colimit F (a * c) ?_⟩
    intro i
    obtain ⟨j, hij, hzero⟩ := htest i
    refine ⟨j, hij, fun x ↦ ?_⟩
    obtain ⟨z, hz⟩ := (src i).2 x
    rw [mul_smul, ← map_smul, ← hz, ← comm, ← map_smul, hzero, map_zero]

end SingleLevel

section Numerators

variable {α β : Type*} {k : ℕ}

/-- A numerator array. With the augmented convention, degree `k` has `k` indices. -/
abbrev Cochains (R α : Type*) (k : ℕ) := (Fin k → α) → R

/-- Weighted Čech differential, written on all tuples. -/
def differential (w : α → R) (k : ℕ) :
    Cochains R α k →ₗ[R] Cochains R α (k + 1) where
  toFun x t := ∑ i, (-1 : R) ^ i.val * w (t i) * x (t ∘ i.succAbove)
  map_add' x y := by
    funext t
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    funext t
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl

theorem differential_apply (w : α → R) (x : Cochains R α k) (t : Fin (k + 1) → α) :
    differential w k x t = ∑ i, (-1 : R) ^ i.val * w (t i) * x (t ∘ i.succAbove) :=
  rfl

/-- Insertion in the first slot gives a homotopy for multiplication by that weight. -/
def insertFirst (a : α) (x : Cochains R α (k + 1)) : Cochains R α k :=
  fun t ↦ x (Fin.cons a t)

theorem contraction (w : α → R) (a : α) (x : Cochains R α (k + 1)) :
    insertFirst a (differential w (k + 1) x) =
      w a • x - differential w k (insertFirst a x) := by
  funext t
  unfold insertFirst
  rw [differential_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, Fin.cons_zero, one_mul, Fin.succAbove_zero,
    Fin.cons_comp_succ, Fin.val_succ, pow_succ, mul_neg_one, Fin.cons_succ,
    Fin.cons_comp_succ_succAbove, neg_mul, Finset.sum_neg_distrib,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, differential_apply, sub_eq_add_neg]
  rfl

theorem differential_squared (w : α → R) (x : Cochains R α k) :
    differential w (k + 1) (differential w k x) = 0 := by
  induction k with
  | zero =>
    funext t
    simp [differential_apply, Fin.sum_univ_succ, mul_left_comm, mul_comm, mul_assoc]
    rw [add_neg_eq_zero, Subsingleton.elim ((t ∘ Fin.succ) ∘ Fin.succ)
      ((t ∘ Fin.succAbove 1) ∘ Fin.succ)]
    ac_rfl
  | succ k ih =>
    funext t
    rw [← Fin.cons_self_tail t]
    change insertFirst _ (differential w _ (differential w _ x)) _ = 0
    rw [contraction, contraction, map_sub, map_smul, ih, sub_zero, sub_self]
    rfl

/-- Pullback of numerators along a change of charts with denominator ratios `u`. -/
def pull (p : β → α) (u : β → R) (k : ℕ) :
    Cochains R α k →ₗ[R] Cochains R β k where
  toFun x t := (∏ i, u (t i)) * x (p ∘ t)
  map_add' x y := by
    funext t
    simp only [Pi.add_apply, mul_add]
  map_smul' a x := by
    funext t
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ac_rfl

theorem pull_apply (p : β → α) (u : β → R) (x : Cochains R α k) (t : Fin k → β) :
    pull p u k x t = (∏ i, u (t i)) * x (p ∘ t) := rfl

/-- Commutation holds even on tuples with repeated projected indices. -/
theorem differential_pull (p : β → α) (u : β → R) (w : α → R) (v : β → R)
    (hv : ∀ b, v b = w (p b) * u b) (x : Cochains R α k) :
    differential v k (pull p u k x) = pull p u (k + 1) (differential w k x) := by
  funext t
  simp only [differential_apply, pull_apply, Finset.mul_sum, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [hv, Fin.prod_univ_succAbove (fun j ↦ u (t j)) i, Function.comp_assoc]
  ac_rfl

/-- Refinement by a product list and an increase of the common denominator
from level `m` to level `r`, as in the finite-module criterion. -/
def productPull (f : α → R) (h : β → R) (m r k : ℕ) :
    Cochains R α k →ₗ[R] Cochains R (α × β) k :=
  pull Prod.fst (fun p ↦ f p.1 ^ (r - m) * h p.2 ^ r) k

theorem differential_productPull (f : α → R) (h : β → R) {m r : ℕ}
    (hmr : m ≤ r) (x : Cochains R α k) :
    differential (fun p : α × β ↦ (f p.1 * h p.2) ^ r) k (productPull f h m r k x) =
      productPull f h m r (k + 1) (differential (fun i ↦ f i ^ m) k x) := by
  apply differential_pull
  intro p
  rw [mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hmr]

end Numerators

section Ideals

variable {α β : Type*} {k m r : ℕ}

/-- The condition on numerators in the degree-zero part of a Rees localization. -/
def IntegralArray (I : Ideal R) (m : ℕ) (x : Cochains R α k) : Prop :=
  ∀ t, x t ∈ I ^ (k * m)

theorem integral_differential (I : Ideal R) (f : α → R) (hf : ∀ i, f i ∈ I)
    {x : Cochains R α k} (hx : IntegralArray I m x) :
    IntegralArray I m (differential (fun i ↦ f i ^ m) k x) := by
  intro t
  rw [differential_apply, Nat.succ_mul, add_comm, pow_add]
  apply Submodule.sum_mem
  intro i _
  rw [mul_assoc]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (Ideal.pow_mem_pow (hf _) m) (hx _))

private theorem product_mem {I : Ideal R} (z : Fin k → R) (hz : ∀ i, z i ∈ I) :
    (∏ i, z i) ∈ I ^ k := by
  simpa using (Ideal.prod_mem_prod (s := Finset.univ) (I := fun _ ↦ I)
    (x := z) fun i _ ↦ hz i)

/-- In the product refinement the numerator belongs to the required power of
the product ideal without any cancellation hypothesis on the chart denominators. -/
theorem integral_productPull (I J : Ideal R) (f : α → R) (h : β → R)
    (hf : ∀ i, f i ∈ I) (hh : ∀ a, h a ∈ J)
    (hmr : m ≤ r) {x : Cochains R α k} (hx : IntegralArray I m x) :
    IntegralArray (I * J) r (productPull f h m r k x) := by
  intro t
  unfold productPull
  rw [pull_apply, Finset.prod_mul_distrib, mul_pow, mul_right_comm]
  apply Ideal.mul_mem_mul
  · have he : k * r = (r - m) * k + k * m := by
      rw [Nat.mul_comm (r - m), ← Nat.mul_add, Nat.sub_add_cancel hmr]
    rw [he, pow_add, pow_mul]
    exact Ideal.mul_mem_mul (product_mem _ fun i ↦ Ideal.pow_mem_pow (hf _) _) (hx _)
  · rw [Nat.mul_comm, pow_mul]
    exact product_mem _ fun i ↦ Ideal.pow_mem_pow (hh _) _

end Ideals

section Alternating

variable {α β : Type*} {k : ℕ}

/-- Adjacent swaps change sign and consecutive equal arguments give zero. The
latter condition is imposed separately so that the definition works in characteristic two. -/
def Alternates : {n : ℕ} → Cochains R α n → Prop
  | 0, _ => True
  | 1, _ => True
  | _n + 2, x =>
    (∀ a, Alternates (insertFirst a x)) ∧
    (∀ a, insertFirst a (insertFirst a x) = 0) ∧
    (∀ a b, insertFirst b (insertFirst a x) = -insertFirst a (insertFirst b x))

@[simp] private lemma insert_sub (a : α) (x y : Cochains R α (k + 1)) :
    insertFirst a (x - y) = insertFirst a x - insertFirst a y := rfl

@[simp] private lemma insert_smul (a : α) (c : R) (x : Cochains R α (k + 1)) :
    insertFirst a (c • x) = c • insertFirst a x := rfl

theorem Alternates.insert {x : Cochains R α (k + 1)} (h : Alternates x) (a : α) :
    Alternates (insertFirst a x) := by
  cases k with
  | zero => trivial
  | succ n => exact h.1 a

theorem Alternates.sub {x y : Cochains R α k} (hx : Alternates x) (hy : Alternates y) :
    Alternates (x - y) := by
  induction k using Nat.twoStepInduction with
  | zero => trivial
  | one => trivial
  | more n _ ih =>
    rw [Alternates] at hx hy ⊢
    refine ⟨fun a ↦ ih (hx.1 a) (hy.1 a), fun a ↦ ?_, fun a b ↦ ?_⟩
    · rw [insert_sub, insert_sub, hx.2.1, hy.2.1, sub_zero]
    · rw [insert_sub, insert_sub, insert_sub, insert_sub, hx.2.2 a b, hy.2.2 a b,
        neg_sub_neg, neg_sub]

theorem Alternates.smul {x : Cochains R α k} (hx : Alternates x) (a : R) :
    Alternates (a • x) := by
  induction k using Nat.twoStepInduction with
  | zero => trivial
  | one => trivial
  | more n _ ih =>
    rw [Alternates] at hx ⊢
    refine ⟨fun b ↦ ih (hx.1 b), fun b ↦ ?_, fun b c ↦ ?_⟩
    · rw [insert_smul, insert_smul, hx.2.1, smul_zero]
    · rw [insert_smul, insert_smul, insert_smul, insert_smul, hx.2.2 b c, smul_neg]

private lemma insert_two (w : α → R) (a b : α) (x : Cochains R α (k + 2)) :
    insertFirst b (insertFirst a (differential w (k + 2) x)) =
      (w a • insertFirst b x - w b • insertFirst a x) +
        differential w k (insertFirst b (insertFirst a x)) := by
  rw [contraction, insert_sub, insert_smul, contraction, sub_sub_eq_add_sub, add_sub_right_comm]

private lemma insert_two_one (w : α → R) (a b : α) (x : Cochains R α 1) :
    insertFirst b (insertFirst a (differential w 1 x)) =
      w a • insertFirst b x - w b • insertFirst a x := by
  rw [contraction, insert_sub, insert_smul]
  congr 1
  funext t
  simp [insertFirst, differential_apply]

theorem Alternates.diff {x : Cochains R α k} (hx : Alternates x) (w : α → R) :
    Alternates (differential w k x) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [Alternates]
    refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a b ↦ ?_⟩
    · rw [contraction]
      exact (hx.smul _).sub (ih (hx.insert a))
    · cases k with
      | zero => rw [insert_two_one, sub_self]
      | succ k =>
        rw [Alternates] at hx
        rw [insert_two, sub_self, hx.2.1, map_zero, zero_add]
    · cases k with
      | zero => rw [insert_two_one, insert_two_one, neg_sub]
      | succ k =>
        rw [Alternates] at hx
        rw [insert_two, insert_two, hx.2.2 a b, map_neg, neg_add, neg_sub]

private theorem insert_pull (p : β → α) (u : β → R) (x : Cochains R α (k + 1)) (a : β) :
    insertFirst a (pull p u (k + 1) x) = u a • pull p u k (insertFirst (p a) x) := by
  funext t
  have eq : p ∘ Fin.cons a t = Fin.cons (p a) (p ∘ t) :=
    funext (Fin.cases (by simp) fun i ↦ by simp)
  simp only [insertFirst, pull_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    mul_assoc, eq, Pi.smul_apply, smul_eq_mul]

theorem Alternates.pullback {x : Cochains R α k} (hx : Alternates x) (p : β → α) (u : β → R) :
    Alternates (pull p u k x) := by
  induction k using Nat.twoStepInduction with
  | zero => trivial
  | one => trivial
  | more n _ ih =>
    rw [Alternates] at hx ⊢
    refine ⟨fun b ↦ ?_, fun b ↦ ?_, fun b c ↦ ?_⟩
    · rw [insert_pull]
      exact (ih (hx.1 _)).smul _
    · rw [insert_pull, insert_smul, insert_pull, hx.2.1, map_zero, smul_zero, smul_zero]
    · rw [insert_pull, insert_smul, insert_pull, insert_pull, insert_smul, insert_pull,
        hx.2.2 (p b) (p c), map_neg, smul_neg, smul_neg, smul_comm]

end Alternating

section Complex

variable {α β : Type*} {k m r : ℕ}

theorem alternates_zero : Alternates (0 : Cochains R α k) := by
  induction k using Nat.twoStepInduction with
  | zero => trivial
  | one => trivial
  | more n _ ih =>
    rw [Alternates]
    exact ⟨fun _ ↦ ih, fun _ ↦ rfl, fun _ _ ↦ (neg_zero (G := Cochains R α n)).symm⟩

/-- The module of integral alternating numerator arrays. -/
def terms (f : α → R) (m k : ℕ) : Submodule R (Cochains R α k) where
  carrier := {x | Alternates x ∧ IntegralArray (Ideal.span (Set.range f)) m x}
  zero_mem' := ⟨alternates_zero, fun _ ↦ Submodule.zero_mem _⟩
  add_mem' := by
    intro x y hx hy
    have hn : Alternates (-y) := by simpa using hy.1.smul (-1 : R)
    exact ⟨by simpa using hx.1.sub hn, fun t ↦ Submodule.add_mem _ (hx.2 t) (hy.2 t)⟩
  smul_mem' := fun a _ hx ↦ ⟨hx.1.smul a, fun t ↦ Submodule.smul_mem _ a (hx.2 t)⟩

/-- Cycles in the term of index `k`. -/
def cycles (f : α → R) (m k : ℕ) : Submodule R (Cochains R α k) :=
  terms f m k ⊓ LinearMap.ker (differential (fun i ↦ f i ^ m) k)

/-- Previous differential with codomain restricted to cycles. -/
def boundaries (f : α → R) (m k : ℕ) : terms f m k →ₗ[R] cycles f m (k + 1) :=
  ((differential (fun i ↦ f i ^ m) k).comp (terms f m k).subtype).codRestrict
    (cycles f m (k + 1)) fun x ↦
      ⟨⟨x.property.1.diff (fun i ↦ f i ^ m), integral_differential (Ideal.span (Set.range f)) f
        (fun i ↦ Ideal.subset_span ⟨i, rfl⟩) (m := m) (x := x.val) x.property.2⟩,
        differential_squared (fun i ↦ f i ^ m) x.val⟩

/-- List of all pairwise products, giving the common refinement. -/
def combine (f : α → R) (h : β → R) (p : α × β) : R := f p.1 * h p.2

theorem span_combine (f : α → R) (h : β → R) :
    Ideal.span (Set.range (combine f h)) =
      Ideal.span (Set.range f) * Ideal.span (Set.range h) := by
  rw [Ideal.span_mul_span]
  congr 1
  ext z
  constructor
  · rintro ⟨⟨i, a⟩, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact ⟨(i, a), rfl⟩

theorem productPull_mem (f : α → R) (h : β → R) (hmr : m ≤ r)
    {x : Cochains R α k} (hx : x ∈ terms f m k) :
    productPull f h m r k x ∈ terms (combine f h) r k := by
  refine ⟨hx.1.pullback _ _, ?_⟩
  rw [span_combine]
  exact integral_productPull (Ideal.span (Set.range f)) (Ideal.span (Set.range h)) f h
    (fun i ↦ Ideal.subset_span ⟨i, rfl⟩)
    (fun a ↦ Ideal.subset_span ⟨a, rfl⟩) hmr hx.2

/-- Refinement on the actual submodules of integral alternating cycles. -/
def refineCycles (f : α → R) (h : β → R) (hmr : m ≤ r) (k : ℕ) :
    cycles f m k →ₗ[R] cycles (combine f h) r k :=
  ((productPull f h m r k).comp (cycles f m k).subtype).codRestrict
    (cycles (combine f h) r k) fun x ↦ by
      refine ⟨productPull_mem _ _ hmr x.property.1, ?_⟩
      change differential (fun p : α × β ↦ (f p.1 * h p.2) ^ r) k
        (productPull f h m r k x.val) = 0
      rw [differential_productPull f h hmr, LinearMap.mem_ker.mp x.property.2, map_zero]

theorem refine_boundaries (f : α → R) (h : β → R) (hmr : m ≤ r) (k : ℕ) :
    LinearMap.range (boundaries f m k) ≤
      (LinearMap.range (boundaries (combine f h) r k)).comap (refineCycles f h hmr (k + 1)) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨⟨_, productPull_mem _ _ hmr x.property⟩,
    Subtype.ext (differential_productPull f h hmr x.val)⟩

/-- Refinement on the cohomology of the finite numerator complexes. -/
def refineClasses (f : α → R) (h : β → R) (hmr : m ≤ r) (k : ℕ) :=
  (LinearMap.range (boundaries f m k)).mapQ
    (LinearMap.range (boundaries (combine f h) r k))
    (refineCycles f h hmr (k + 1)) (refine_boundaries f h hmr k)

/-- The test on cohomology is exactly the finite system of boundary equations.
For `H^k` on a blowup the augmented numerator index is `k + 1`. -/
theorem refinement_equations (w : R) (f : α → R) (h : β → R) (hmr : m ≤ r) (k : ℕ) :
    (∀ x, w • refineClasses f h hmr k x = 0) ↔
    (∀ z ∈ terms f m (k + 1), differential (fun i ↦ f i ^ m) (k + 1) z = 0 →
      ∃ b ∈ terms (combine f h) r k,
        differential (fun p ↦ combine f h p ^ r) k b = w • productPull f h m r (k + 1) z) := by
  unfold refineClasses
  rw [quotient_test_iff]
  constructor
  · intro hs z hz hd
    obtain ⟨b, he⟩ := hs ⟨z, hz, hd⟩
    exact ⟨b.val, b.property, congrArg Subtype.val he⟩
  · intro hs z
    obtain ⟨b, hb, he⟩ := hs z.val z.property.1 z.property.2
    exact ⟨⟨b, hb⟩, Subtype.ext he⟩

end Complex

section LevelOne

open scoped Pointwise

variable {α β : Type*} {m N k : ℕ}

/-- A list of monomials generating exactly the indicated ideal power. -/
def words (f : α → R) (n : ℕ) (a : Fin n → α) : R := ∏ i, f (a i)

theorem span_words (f : α → R) (n : ℕ) :
    Ideal.span (Set.range (words f n)) = Ideal.span (Set.range f) ^ n := by
  have hs : Set.range (words f n) = (Set.range f) ^ n := by
    ext z
    rw [Set.mem_pow_iff_prod]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨fun i ↦ f (a i), fun i ↦ ⟨a i, rfl⟩, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      choose a ha using hg
      exact ⟨a, Finset.prod_congr rfl fun i _ ↦ ha i⟩
  rw [hs]
  exact (Submodule.span_pow (R := R) (Set.range f) n).symm

/-- The pigeonhole argument that allows a level-`m` source to be replaced by a
level-one source, including when some generators are zero divisors. -/
theorem diagonal_reduction [Fintype α] (f : α → R) (hm : m ≤ N)
    (hN : (m - 1) * Fintype.card α < N) :
    Ideal.span (Set.range (fun i ↦ f i ^ m)) * Ideal.span (Set.range f) ^ (N - m) =
      Ideal.span (Set.range f) ^ N := by
  classical
  let I := Ideal.span (Set.range f)
  have mem (i : α) : f i ∈ I := Ideal.subset_span (Set.mem_range_self i)
  apply le_antisymm
  · have he : Ideal.span (Set.range (fun i ↦ f i ^ m)) ≤ I ^ m := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Ideal.pow_mem_pow (mem i) m
    calc
      _ ≤ I ^ m * I ^ (N - m) := mul_le_mul_left he _
      _ = I ^ N := by rw [← pow_add, Nat.add_sub_of_le hm]
  · rw [← span_words f N]
    apply Ideal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    have large : ∃ i, m ≤ (Finset.univ.filter fun j ↦ a j = i).card := by
      by_contra hn
      have hb := Finset.card_le_mul_card_image_of_maps_to (s := Finset.univ)
        (t := Finset.univ) (f := a) (fun _ _ ↦ Finset.mem_univ _) (m - 1)
        (fun i _ ↦ Nat.le_sub_one_of_lt (lt_of_not_ge (fun h ↦ hn ⟨i, h⟩)))
      exact (not_le_of_gt hN) (by simpa using hb)
    obtain ⟨i, hi⟩ := large
    obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hi
    have he : (∏ j ∈ s, f (a j)) = f i ^ m := by
      rw [← hcard, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun j hj ↦ congrArg f (Finset.mem_filter.mp (hs hj)).2
    have hc : (∏ j ∈ Finset.univ \ s, f (a j)) ∈ I ^ (N - m) := by
      simpa [Finset.card_sdiff_of_subset (Finset.subset_univ s), hcard] using
        (Ideal.prod_mem_prod (s := Finset.univ \ s) (I := fun _ ↦ I)
          (x := fun j ↦ f (a j)) fun j _ ↦ mem (a j))
    unfold words
    rw [← Finset.prod_sdiff (Finset.subset_univ s), he]
    exact Ideal.mul_mem_mul_rev (Ideal.subset_span (Set.mem_range_self i)) hc

/-- The level-one list. -/
def diagonal (f : α → R) (m N : ℕ) :=
  combine (fun i ↦ f i ^ m) (words f (N - m))

theorem span_diagonal [Fintype α] (f : α → R) (hm : m ≤ N)
    (hN : (m - 1) * Fintype.card α < N) :
    Ideal.span (Set.range (diagonal f m N)) = Ideal.span (Set.range f) ^ N := by
  rw [diagonal, span_combine, span_words, diagonal_reduction f hm hN]

/-- The numerator change for the diagonal chart map. -/
def diagonalPull (f : α → R) (m N k : ℕ) :
    Cochains R α k →ₗ[R] Cochains R (α × (Fin (N - m) → α)) k :=
  pull Prod.fst (fun p ↦ words f (N - m) p.2) k

theorem diagonalPull_differential (f : α → R) (m N : ℕ) (x : Cochains R α k) :
    differential (fun a ↦ diagonal f m N a ^ 1) k (diagonalPull f m N k x) =
      diagonalPull f m N (k + 1) (differential (fun i ↦ f i ^ m) k x) := by
  apply differential_pull
  intro p
  rw [pow_one]
  rfl

theorem diagonalPull_mem [Fintype α] (f : α → R) (hm : m ≤ N)
    (hN : (m - 1) * Fintype.card α < N)
    {x : Cochains R α k} (hx : x ∈ terms f m k) :
    diagonalPull f m N k x ∈ terms (diagonal f m N) 1 k := by
  refine ⟨hx.1.pullback _ _, ?_⟩
  intro t
  rw [span_diagonal f hm hN, Nat.mul_one, ← pow_mul, Nat.mul_comm N,
    show k * N = (N - m) * k + k * m by
      rw [Nat.mul_comm (N - m), ← Nat.mul_add, Nat.sub_add_cancel hm], pow_add, pow_mul]
  apply Ideal.mul_mem_mul _ (hx.2 (Prod.fst ∘ t))
  apply product_mem
  intro i
  rw [← span_words]
  exact Ideal.subset_span (Set.mem_range_self _)

/-- Replacing the entire level by a generating list at level one preserves cycles. -/
theorem diagonalPull_cycles [Fintype α] (f : α → R) (hm : m ≤ N)
    (hN : (m - 1) * Fintype.card α < N)
    {x : Cochains R α k} (hx : x ∈ cycles f m k) :
    diagonalPull f m N k x ∈ cycles (diagonal f m N) 1 k := by
  refine ⟨diagonalPull_mem _ hm hN hx.1, LinearMap.mem_ker.mpr ?_⟩
  rw [diagonalPull_differential, LinearMap.mem_ker.mp hx.2, map_zero]

/-- The composite ratio for a product refinement out of level one followed by
the diagonal change back to level one. -/
def ratio (f : α → R) (h : β → R) (r N : ℕ)
    (p : (α × β) × (Fin (N - r) → α × β)) : R :=
  (f p.1.1 ^ (r - 1) * h p.1.2 ^ r) * words (combine f h) (N - r) p.2

theorem diagonal_ratio (f : α → R) (h : β → R) {r : ℕ} (hr : 1 ≤ r)
    (p : (α × β) × (Fin (N - r) → α × β)) :
    diagonal (combine f h) r N p = f p.1.1 * ratio f h r N p := by
  change (f p.1.1 * h p.1.2) ^ r * _ = _
  rw [ratio, mul_pow, ← mul_assoc, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hr]

theorem diagonal_composite (f : α → R) (h : β → R) (r N : ℕ) (x : Cochains R α k) :
    diagonalPull (combine f h) r N k (productPull f h 1 r k x) =
    pull (fun p ↦ p.1.1) (ratio f h r N) k x := by
  funext t
  simp only [diagonalPull, productPull, pull_apply, Function.comp_apply, ratio,
    Finset.prod_mul_distrib]
  rw [mul_left_comm, mul_assoc]
  simp only [mul_assoc]
  rfl

/-- The denominator-one refinement really generates the product ideal. -/
theorem ratio_ideal [Fintype α] [Fintype β] (f : α → R) (h : β → R)
    {r : ℕ} (hr : 1 ≤ r) (hm : r ≤ N) (hN : (r - 1) * Fintype.card (α × β) < N) :
    Ideal.span (Set.range (diagonal (combine f h) r N)) =
      Ideal.span (Set.range f) * Ideal.span (Set.range (ratio f h r N)) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨p, rfl⟩
    rw [diagonal_ratio f h hr]
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_range_self _))
      (Ideal.subset_span (Set.mem_range_self _))
  · rw [span_diagonal _ hm hN, Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨p, rfl⟩, rfl⟩
    let I := Ideal.span (Set.range f)
    change f i * ratio f h r N p ∈ Ideal.span (Set.range (combine f h)) ^ N
    have mem (a : α) : f a ∈ I := Ideal.subset_span (Set.mem_range_self a)
    have mw : words (combine f h) (N - r) p.2 ∈
        Ideal.span (Set.range (combine f h)) ^ (N - r) := by
      rw [← span_words]
      exact Ideal.subset_span (Set.mem_range_self _)
    rw [ratio, ← mul_assoc, ← mul_assoc]
    have split (L : Ideal R) : L ^ N = L ^ r * L ^ (N - r) := by
      rw [← pow_add, Nat.add_sub_of_le hm]
    rw [split]
    apply Ideal.mul_mem_mul _ mw
    rw [span_combine, mul_pow]
    apply Ideal.mul_mem_mul _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self _)) r)
    have eqI : I ^ r = I * I ^ (r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hr]
    change f i * _ ∈ I ^ r
    rw [eqI]
    exact Ideal.mul_mem_mul (mem i) (Ideal.pow_mem_pow (mem _) _)

/-- Given a single product refinement with arbitrary target denominator, the
explicit level-one list supplies solutions for *all* source cocycles. The list,
the index map and the ratios are independent of the cohomological degree. -/
theorem level_one_equations [Fintype α] [Fintype β] (w : R) (f : α → R) (h : β → R)
    {r : ℕ} (hr : 1 ≤ r) (hm : r ≤ N) (hN : (r - 1) * Fintype.card (α × β) < N)
    (k : ℕ) (htest : ∀ x, w • refineClasses f h hr k x = 0) :
    ∀ z ∈ terms f 1 (k + 1), differential f (k + 1) z = 0 →
      ∃ b ∈ terms (diagonal (combine f h) r N) 1 k,
        differential (diagonal (combine f h) r N) k b =
          w • pull (fun p ↦ p.1.1) (ratio f h r N) (k + 1) z := by
  intro z hz hd
  obtain ⟨y, hy, he⟩ := (refinement_equations w f h hr k).mp htest z hz (by
    simpa only [pow_one] using hd)
  refine ⟨_, diagonalPull_mem _ hm hN hy, ?_⟩
  have eq := diagonalPull_differential (combine f h) r N y
  simp only [pow_one] at eq
  rw [eq, he, map_smul, diagonal_composite]

end LevelOne

end ScottishThirtyNine
