module

public import LocalPerfectoid.Questions.Q30.Correction
public import LocalPerfectoid.Questions.Q30.Annulus
public import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-!
# Grouping residue coefficients for the correction estimate

A polynomial can be expanded using a single word at each active index.
For a fraction, clearing the denominator to a p-th power avoids introducing
any extra differentiated factors. In particular the number of corrections
needed at an index does not depend on the degrees of the numerator or the
denominator. This is the residue field step in §3 of `notes/Problem30Stalk.md`.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Correction
open MvPolynomial

variable {F : Type} [Field F] {p : ℕ}

/-- One summand to which the uniform correction estimate applies. -/
def Grouped (p : ℕ) (z : Coeff F) : Prop :=
  ∃ (c : Coeff F) (E : Finset ℕ) (f : ℕ → Word), c ≠ 0 ∧
    c ^ p * ∏ i ∈ E, (f i).eval (letterVar F i) = z

theorem letterVar_ne_zero (i : ℕ) (x : Letter) : letterVar F i x ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero _)

theorem word_ne_zero (i : ℕ) (f : Word) : f.eval (letterVar F i) ≠ 0 := by
  suffices ∀ l : List Letter, (l.map (letterVar F i)).prod ≠ 0 from this f.letters
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_ne_zero (letterVar_ne_zero i x) ih

theorem Grouped.ne_zero {z : Coeff F} (h : Grouped p z) : z ≠ 0 := by
  obtain ⟨c, E, f, hc, rfl⟩ := h
  exact mul_ne_zero (pow_ne_zero _ hc)
    (Finset.prod_ne_zero_iff.mpr fun i _ => word_ne_zero i (f i))

/-- Multiplying by another letter lengthens a word if the index was
already present. Only a new index enlarges the set of factors. -/
theorem Grouped.mul_letter {z : Coeff F} (h : Grouped p z) (i : ℕ) (x : Letter) :
    Grouped p (z * letterVar F i x) := by
  obtain ⟨c, E, f, hc, rfl⟩ := h
  by_cases hi : i ∈ E
  · let g := Function.update f i (Word.cons x (f i))
    refine ⟨c, E, g, hc, ?_⟩
    have he : (∏ j ∈ E.erase i, (g j).eval (letterVar F j)) =
        ∏ j ∈ E.erase i, (f j).eval (letterVar F j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [show g j = f j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
    rw [← Finset.mul_prod_erase E (fun j => (g j).eval (letterVar F j)) hi,
      ← Finset.mul_prod_erase E (fun j => (f j).eval (letterVar F j)) hi, he,
      show g i = Word.cons x (f i) from Function.update_self ..]
    simp only [Word.eval, Word.letters, List.map_cons, List.prod_cons]
    ring
  · let g := Function.update f i (Word.cons x .one)
    refine ⟨c, insert i E, g, hc, ?_⟩
    have he : (∏ j ∈ E, (g j).eval (letterVar F j)) =
        ∏ j ∈ E, (f j).eval (letterVar F j) := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      rw [show g j = f j from Function.update_of_ne hji _ _]
    rw [Finset.prod_insert hi, he, show g i = Word.cons x .one from Function.update_self ..]
    simp only [Word.eval, Word.letters, List.map_cons, List.prod_cons, List.map_nil,
      List.prod_nil, mul_one]
    ring

theorem Grouped.div_pow {z y : Coeff F} (h : Grouped p z) (hy : y ≠ 0) :
    Grouped p (z / y ^ p) := by
  obtain ⟨c, E, f, hc, rfl⟩ := h
  refine ⟨c / y, E, f, div_ne_zero hc hy, ?_⟩
  rw [_root_.div_pow, div_mul_eq_mul_div]

/-- Finite expansions in terms satisfying a prescribed predicate. -/
def SumOf {A : Type} [AddCommMonoid A] (P : A → Prop) (x : A) : Prop :=
  ∃ (n : ℕ) (v : Fin n → A), (∀ j, P (v j)) ∧ ∑ j, v j = x

theorem SumOf.add {A : Type} [AddCommMonoid A] {P : A → Prop} {x y : A}
    (hx : SumOf P x) (hy : SumOf P y) : SumOf P (x + y) := by
  obtain ⟨n, u, hu, rfl⟩ := hx
  obtain ⟨m, v, hv, rfl⟩ := hy
  refine ⟨n + m, Fin.append u v, ?_, ?_⟩
  · intro j
    induction j using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hu i
    | right i => rw [Fin.append_right]; exact hv i
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

theorem SumOf.sum {A ι : Type} [AddCommMonoid A] {P : A → Prop}
    (s : Finset ι) (v : ι → A) (h : ∀ i ∈ s, SumOf P (v i)) :
    SumOf P (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

abbrev Expanded (p : ℕ) (z : Coeff F) := SumOf (Grouped p) z

theorem Expanded.mul_letter {z : Coeff F} (h : Expanded p z) (i : ℕ) (x : Letter) :
    Expanded p (z * letterVar F i x) := by
  obtain ⟨n, u, hu, rfl⟩ := h
  exact ⟨n, fun j => u j * letterVar F i x, fun j => (hu j).mul_letter i x,
    (Finset.sum_mul ..).symm⟩

theorem Expanded.div_pow {z y : Coeff F} (h : Expanded p z) (hy : y ≠ 0) :
    Expanded p (z / y ^ p) := by
  obtain ⟨n, u, hu, rfl⟩ := h
  exact ⟨n, fun j => u j / y ^ p, fun j => (hu j).div_pow hy,
    by simp only [div_eq_mul_inv, Finset.sum_mul]⟩

variable (p) [NeZero p] [PerfectRing F p]

theorem expanded_polynomial (x : MvPolynomial (ℕ × Letter) F) :
    Expanded p (algebraMap _ (Coeff F) x) := by
  let ι := algebraMap (MvPolynomial (ℕ × Letter) F) (Coeff F)
  induction x using MvPolynomial.induction_on with
  | C a =>
    by_cases ha : a = 0
    · subst a
      exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, by simp⟩
    let c := ι (C ((powMulEquiv F p).symm a))
    have hc : c ^ p = ι (C a) := by
      unfold c
      rw [← map_pow, ← map_pow, powMulEquiv_symm_pow_p]
    have hn : c ≠ 0 := by
      intro h
      rw [h, zero_pow (NeZero.ne p)] at hc
      have he : ι (C a) = ι (C 0) := by rw [map_zero, map_zero]; exact hc.symm
      exact ha ((C_injective (ℕ × Letter) F)
        ((IsFractionRing.injective (MvPolynomial (ℕ × Letter) F) (Coeff F)) he))
    refine ⟨1, fun _ => c ^ p, fun _ => ⟨c, ∅, fun _ => .one, hn, by simp⟩, ?_⟩
    simpa using hc
  | add x y hx hy =>
    rw [map_add]
    exact hx.add hy
  | mul_X x i hx =>
    rw [map_mul]
    exact hx.mul_letter i.1 i.2

/-- Clearing a denominator to its p-th power introduces a p-th power
in the coefficient of each summand and no new index in that summand. -/
theorem expanded (z : Coeff F) : Expanded p z := by
  let ι := algebraMap (MvPolynomial (ℕ × Letter) F) (Coeff F)
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (ℕ × Letter) F) z
  have hn : ι y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hy)
  have he : ι (x * y ^ (p - 1)) / ι y ^ p = ι x / ι y := by
    rw [div_eq_div_iff (pow_ne_zero _ hn) hn, map_mul, map_pow, mul_assoc,
      ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne p))]
  exact he ▸ (expanded_polynomial p (x * y ^ (p - 1))).div_pow hn

/-- Explicit grouped expansion of every residue coefficient, with one word
per active index and no zero terms. In characteristic p, the p-th powers
are killed by every derivation. The algebraic grouping itself only requires
surjectivity of powering on the ground field. -/
theorem grouped_expansion (z : Coeff F) :
    ∃ (n : ℕ) (c : Fin n → Coeff F) (E : Fin n → Finset ℕ) (f : Fin n → ℕ → Word),
      (∀ j, c j ≠ 0) ∧
      (∑ j, c j ^ p * ∏ i ∈ E j, (f j i).eval (letterVar F i)) = z := by
  obtain ⟨n, v, hv, rfl⟩ := expanded p z
  unfold Grouped at hv
  choose c E f hc he using hv
  exact ⟨n, c, E, f, hc, Finset.sum_congr rfl fun j _ => he j⟩

omit [NeZero p] [PerfectRing F p] in
/-- Clearing a p-th power does not introduce a derivative term. -/
theorem diff_pow_zero {K : Type} [CommRing K] [CharP F p] (r : Coeff F →+* K)
    (w : ℕ × Letter → K) (x : Coeff F) : Rational.diff r w (x ^ p) = 0 := by
  have hc : (p : K) = 0 := by
    let ι : F →+* Coeff F :=
      (algebraMap (MvPolynomial (ℕ × Letter) F) (Coeff F)).comp C
    have h := congrArg (r.comp ι) (CharP.cast_eq_zero F p)
    simpa only [map_natCast, map_zero] using h
  change (Rational.lift r w (x ^ p)).snd = _
  rw [map_pow, TrivSqZeroExt.snd_pow, nsmul_eq_mul, hc, zero_mul]

section Mixed
variable {A B : Type} [CommRing A] [CommRing B]

/-- Coefficients of a product of factors with disjoint infinitesimal
indices and a common scalar multiplier. -/
def mixed (a : A) (E : Finset ℕ) (f : ℕ → A × A) (J : Finset ℕ) : A :=
  if J ⊆ E then a * ∏ j ∈ E, if j ∈ J then (f j).2 else (f j).1 else 0

/-- A grouped term satisfies every graph equation as soon as its individual
factors satisfy the identities of `factor_rule` and `factor_off`. -/
theorem mixed_rule (r : A →+* B) (D : A →+ B)
    (rule : ∀ x y, D (x*y) = r x * D y + r y * D x)
    {a : A} (ha : D a = 0) (E : Finset ℕ) (f : ℕ → A × A)
    (i : ℕ) (hi : D (f i).1 = r (f i).2)
    (hoff : ∀ j, j ≠ i → D (f j).1 = 0 ∧ D (f j).2 = 0)
    (J : Finset ℕ) (hJ : i ∉ J) :
    D (mixed a E f J) = r (mixed a E f (insert i J)) := by
  let g (s : Finset ℕ) (j : ℕ) := if j ∈ s then (f j).2 else (f j).1
  have hz (S : Finset ℕ) (hS : i ∉ S) : D (∏ j ∈ S, g J j) = 0 := by
    induction S using Finset.induction_on with
    | empty =>
      have e := rule 1 1
      simp only [one_mul, map_one] at e
      rw [Finset.prod_empty]
      exact add_left_cancel (show D 1 + D 1 = D 1 + 0 by rw [← e, add_zero])
    | insert j S hj ih =>
      have hji : j ≠ i := fun h => hS (h ▸ Finset.mem_insert_self j S)
      have hgj : D (g J j) = 0 := by
        unfold g
        split
        · exact (hoff j hji).2
        · exact (hoff j hji).1
      rw [Finset.prod_insert hj, rule, hgj, ih (fun h => hS (Finset.mem_insert_of_mem h)),
        mul_zero, mul_zero, add_zero]
  unfold mixed
  simp only [Finset.insert_subset_iff]
  by_cases hsub : J ⊆ E
  · rw [ite_eq_left hsub, rule, ha, mul_zero, add_zero]
    by_cases hE : i ∈ E
    · rw [ite_eq_left (show i ∈ E ∧ J ⊆ E from ⟨hE, hsub⟩), map_mul]
      congr 1
      change D (∏ j ∈ E, g J j) = r (∏ j ∈ E, g (insert i J) j)
      have he : (∏ j ∈ E.erase i, g (insert i J) j) = ∏ j ∈ E.erase i, g J j := by
        apply Finset.prod_congr rfl
        intro j hj
        simp [g, (Finset.mem_erase.mp hj).1]
      rw [← Finset.mul_prod_erase E (g J) hE, ← Finset.mul_prod_erase E (g (insert i J)) hE,
        he, rule, hz (E.erase i) (Finset.notMem_erase i E), mul_zero, zero_add, map_mul, mul_comm]
      simp [g, hJ, hi]
    · rw [ite_eq_right (fun h : i ∈ E ∧ J ⊆ E => hE h.1), map_zero]
      change r a * D (∏ j ∈ E, g J j) = 0
      rw [hz E hE, mul_zero]
  · rw [ite_eq_right hsub, ite_eq_right (fun h : i ∈ E ∧ J ⊆ E => hsub h.2), map_zero, map_zero]

end Mixed

end ScottishThirty.Correction

namespace ScottishThirty.Annulus
open Correction UniformSpace
variable {F : Type} [Field F] {l r : ℝ}

/-- The basic Laurent terms in the proof of the difference estimate. -/
def scalarTerms (p : ℕ) : Set (R (Coeff F) l r) :=
  {x | ∃ (i : Exp) (a : Coeff F), Grouped p a ∧ term i a = x}

variable (p : ℕ) [NeZero p] [PerfectRing F p]

/-- Expand a Laurent polynomial without increasing the norm of any summand. -/
theorem polynomial_expansion (x : Poly (Coeff F) l r) {C : ℝ} (hx : ‖x‖ ≤ C) :
    SumOf (fun z : R (Coeff F) l r => z ∈ scalarTerms p ∧ ‖z‖ ≤ C) x := by
  let ι := Completion.coeRingHom (α := Poly (Coeff F) l r)
  have he : (∑ i ∈ (cf x).support, mono i (cf x i) : Poly (Coeff F) l r) = x :=
    AddMonoidAlgebra.sum_coeff_single (x : AddMonoidAlgebra (Coeff F) Exp)
  have he' : (∑ i ∈ (cf x).support, term i (cf x i) : R (Coeff F) l r) = x :=
    (map_sum ι _ _).symm.trans (congrArg ι he)
  rw [← he']
  apply SumOf.sum
  intro i hi
  have hle : W l r i ≤ C := (term_le x i (Finsupp.mem_support_iff.mp hi)).trans hx
  obtain ⟨n, v, hv, h⟩ := expanded p (cf x i)
  refine ⟨n, fun j => term i (v j), fun j => ⟨⟨i, v j, hv j, rfl⟩, ?_⟩, ?_⟩
  · exact (norm_term i (hv j).ne_zero).trans_le hle
  · let φ : Coeff F →+ R (Coeff F) l r := ι.toAddMonoidHom.comp
      (show Coeff F →+ Poly (Coeff F) l r from AddMonoidAlgebra.singleAddHom i)
    exact (map_sum φ _ _).symm.trans (congrArg φ h)

/-- The generating-set approximation required by `Patching.onto_of_terms`
for the ordinary annulus, including a singleton overlap. -/
theorem annulus_expansion {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (y : R (Coeff F) l r) :
    ∃ (n : ℕ) (v : Fin n → R (Coeff F) l r),
      (∀ j, v j ∈ scalarTerms p) ∧ (∀ j, ‖v j‖ ≤ ‖y‖) ∧
      ‖y - ∑ j, v j‖ ≤ δ * ‖y‖ := by
  by_cases hy : y = 0
  · subst y
    exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
  obtain ⟨x, hx⟩ := Completion.denseRange_coe.exists_dist_lt y
    (mul_pos hδ (norm_pos_iff.mpr hy))
  rw [dist_eq_norm] at hx
  have hxy : ‖x‖ ≤ ‖y‖ := by
    rw [← Completion.norm_coe]
    have he := hx.le.trans (mul_le_of_le_one_left (norm_nonneg y) hδ')
    exact (sub_sub_cancel y (x : R (Coeff F) l r)) ▸ norm_diff_le le_rfl he
  obtain ⟨n, v, hv, he⟩ := polynomial_expansion p x hxy
  exact ⟨n, v, fun j => (hv j).1, fun j => (hv j).2, by rw [he]; exact hx.le⟩

end ScottishThirty.Annulus
end
