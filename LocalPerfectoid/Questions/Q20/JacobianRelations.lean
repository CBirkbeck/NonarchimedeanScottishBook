module

public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring

/-! # Square monic relations at a finite unramified algebra

The generators span the target as a module. Expressing each square by a
linear polynomial gives a quadratic relation. Adding multiples of the squares
of these relations prescribes the leading terms without changing the Jacobian.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open MvPolynomial
variable {A B ι : Type} [CommRing A] [CommRing B] [Algebra A B]

set_option backward.isDefEq.respectTransparency false in
private lemma first_relation [Algebra.FormallyUnramified A B]
    [DecidableEq ι] (b : ι → B) (hb : Function.Surjective (aeval (R := A) b))
    (i : ι) :
    ∃ G : MvPolynomial ι A, aeval b G = 0 ∧
      ∀ j, aeval b (pderiv j G) = if i = j then 1 else 0 := by
  let P := Algebra.Generators.ofSurjective b hb
  have he := (P.toExtension.exact_cotangentComplex_toKaehler
    (P.cotangentSpaceBasis i)).mp (Subsingleton.elim _ _)
  obtain ⟨z, hz⟩ := he
  obtain ⟨x, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective z
  refine ⟨x.val, ?_, ?_⟩
  · have hh : x.val ∈ P.ker := x.property
    rw [P.ker_eq_ker_aeval_val] at hh
    exact hh
  intro j
  rw [Algebra.Extension.cotangentComplex_mk] at hz
  have heq := congrArg (fun t ↦ P.cotangentSpaceBasis.repr t j) hz
  rw [P.cotangentSpaceBasis_repr_one_tmul, Module.Basis.repr_self, Finsupp.single_apply] at heq
  exact heq

private lemma degree_X (i : ι) : (X i : MvPolynomial ι A).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial A with h | h
  · rw [Subsingleton.elim (X i : MvPolynomial ι A) 0, totalDegree_zero]
    exact Nat.zero_le _
  exact (totalDegree_X i).le

private lemma linear_representative [Fintype ι] (b : ι → B)
    (hb : Submodule.span A (Set.range b) = ⊤) (x : B) :
    ∃ L : MvPolynomial ι A, L.totalDegree ≤ 1 ∧ aeval b L = x := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A (v := b) (x := x)).mp
    (by rw [hb]; exact Submodule.mem_top)
  refine ⟨∑ i, C (c i) * X i, totalDegree_finsetSum_le (fun i _ ↦ ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact degree_X _)
  · simpa only [map_sum, map_mul, aeval_C, aeval_X, Algebra.smul_def] using hc

private lemma degree_quadratic {L : MvPolynomial ι A} (hL : L.totalDegree ≤ 1)
    (i : ι) : ((X i ^ 2 - L) ^ 2 - X i ^ 4).totalDegree ≤ 3 := by
  have hX : (X i ^ 2 : MvPolynomial ι A).totalDegree ≤ 2 :=
    (totalDegree_pow _ _).trans (by have := degree_X (A := A) i; omega)
  rw [show (X i ^ 2 - L) ^ 2 - X i ^ 4 = L ^ 2 - (L * X i ^ 2 + L * X i ^ 2) by ring]
  apply (totalDegree_sub _ _).trans
  have h : (L * X i ^ 2).totalDegree ≤ 3 := (totalDegree_mul _ _).trans (Nat.add_le_add hL hX)
  exact max_le ((totalDegree_pow _ _).trans (by omega)) ((totalDegree_add _ _).trans (max_le h h))

/-- A finite spanning family and a square system of relations with pure leading
powers of common degree and Jacobian the identity at the specified point. -/
theorem jacobian_relations (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Algebra.FormallyUnramified A B] :
    ∃ (n d : ℕ) (b : Fin n → B) (F : Fin n → MvPolynomial (Fin n) A),
    0 < d ∧ Function.Surjective (aeval (R := A) b) ∧
    (∀ i, (F i - X i ^ d).totalDegree < d) ∧ (∀ i, aeval b (F i) = 0) ∧
    ∀ i j, aeval b (pderiv j (F i)) = if i = j then 1 else 0 := by
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := A) (M := B)
  have hh : Function.Surjective (aeval (R := A) b) := by
    intro x
    obtain ⟨L, _, h⟩ := linear_representative b hb x
    exact ⟨L, h⟩
  choose G hG hG' using first_relation b hh
  choose L hL hL' using fun i ↦ linear_representative b hb (b i ^ 2)
  let m := Finset.univ.sup (fun i ↦ (G i).totalDegree)
  refine ⟨n, m + 4, b, fun i ↦ G i + X i ^ m * (X i ^ 2 - L i) ^ 2,
    by omega, hh, ?_, ?_, ?_⟩
  · intro i
    rw [pow_add, add_sub_assoc, ← mul_sub]
    apply lt_of_le_of_lt (totalDegree_add _ _)
    have hi : (G i).totalDegree ≤ m :=
      Finset.le_sup (f := fun j ↦ (G j).totalDegree) (Finset.mem_univ i)
    have hX : (X i ^ m : MvPolynomial (Fin n) A).totalDegree ≤ m :=
      (totalDegree_pow _ _).trans (by
        simpa using Nat.mul_le_mul_left m (degree_X (A := A) i))
    exact max_lt (by omega) ((totalDegree_mul _ _).trans_lt
      ((Nat.add_le_add hX (degree_quadratic (hL i) i)).trans_lt (by omega)))
  · intro i
    simp [hG, hL']
  · intro i j
    simp [hG', hL']

end ScottishTwenty.Ordinary
end
