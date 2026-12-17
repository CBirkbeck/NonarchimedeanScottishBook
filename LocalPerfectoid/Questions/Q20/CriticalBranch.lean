module
public import LocalPerfectoid.Questions.Q20.CriticalEtale
public import LocalPerfectoid.Questions.Q20.CriticalScalar

/-! # Geometric points over one critical section -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical
open Polynomial Function

variable {S ι R : Type} [CommRing S] [Fintype ι] [CommRing R] [Algebra S R]

namespace Data
variable (D : Data S ι)

def fibre (i : ι) := X ^ D.m i - C ((D.U i).eval (D.a i))
lemma fibre_monic (i) : (D.fibre i).Monic := monic_X_pow_sub_C _ (Nat.succ_ne_zero _)
lemma fibre_deg [Nontrivial S] (i) : 0 < (D.fibre i).natDegree := by
  rw [fibre, natDegree_X_pow_sub_C]
  exact Nat.succ_pos _
lemma fibre_sep (i) : (D.fibre i).Separable :=
  separable_X_pow_sub_C_unit (D.regular i).unit (D.tame i)

variable {K : Type} [Field K] [Algebra S K]
local notation "f" => algebraMap S K

lemma fibre_eq (i) (y : K) : aeval y (D.fibre i) = 0 ↔
    y ^ D.m i = aeval (f (D.a i)) (D.U i) := by
  rw [fibre, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero,
    ← eval_map_algebraMap, eval_map_apply]

lemma move (i j : ι) (h : i ≠ j) : (D.b (f (D.a i)) j) ≠ 0 :=
  (show IsUnit (f (D.a i) - f (D.a j)) from by
  rw [← map_sub]; exact (D.disjoint i j h).map _).ne_zero

lemma residual (x : K) (y : ι → K) (i : ι)
    (hx : aeval x D.F = 0) (he : D.e x y i = 0) (hb : D.b x i ≠ 0) :
    D.h x y i = 0 := by
  rw [D.branch i, map_sub, map_mul, map_pow, map_sub, aeval_X, aeval_C, aeval_C, map_pow] at hx
  change D.b x i ^ D.m i * _ - _ ^ D.m i = 0 at hx
  rw [← sub_eq_zero.mp he, mul_pow] at hx
  exact sub_eq_zero.mpr (mul_left_cancel₀ (pow_ne_zero _ hb) (sub_eq_zero.mp hx)).symm

lemma lift_at (i : ι) (ht : f (D.t i) = 0) (z : K) (hz : aeval z (D.fibre i) = 0) :
    ∃ g : D.Model →ₐ[S] K, g D.x = f (D.a i) ∧ g (D.y i) = z := by
  classical
  let x := f (D.a i)
  let y := fun j ↦ if i = j then z else f (D.t j) / D.b x j
  have hi : y i = z := ite_eq_left rfl
  have hb : D.b x i = 0 := sub_self _
  have hx : aeval x D.F = 0 := by
    rw [D.branch i, map_sub, map_mul, map_pow, map_sub, aeval_X, aeval_C, aeval_C, map_pow]
    change D.b x i ^ _ * _ - _ = 0
    rw [hb, ht, zero_pow (Nat.succ_ne_zero _), zero_mul, sub_self]
  have he (j) : D.e x y j = 0 := by
    by_cases h : i = j
    · subst j; rw [e, hb, zero_mul, ht, sub_self]
    rw [e, show y j = _ from ite_eq_right h, mul_div_cancel₀ _ (D.move i j h), sub_self]
  have h : D.Solution x y := by
    refine ⟨hx, he, fun j ↦ ?_⟩
    by_cases h : i = j
    · subst j; rw [Data.h, hi]; exact sub_eq_zero.mpr ((D.fibre_eq _ _).mp hz)
    exact D.residual x y j hx (he j) (D.move i j h)
  exact ⟨D.lift x y h, D.lift_x _ _ h, (D.lift_y _ _ h i).trans hi⟩

lemma point [IsAlgClosed K] (x : K) (hx : aeval x D.F = 0) :
    ∃ g : D.Model →ₐ[S] K, g D.x = x := by
  classical
  by_cases h : ∀ i, D.b x i ≠ 0
  · let y := fun i ↦ f (D.t i) / D.b x i
    have he (i) : D.e x y i = 0 := sub_eq_zero.mpr (mul_div_cancel₀ _ (h i))
    have hs : D.Solution x y := ⟨hx, he, fun i ↦ D.residual x y i hx (he i) (h i)⟩
    exact ⟨D.lift x y hs, D.lift_x _ _ hs⟩
  push Not at h
  obtain ⟨i, hi⟩ := h
  rw [D.branch i, map_sub, map_mul, map_pow, map_sub, aeval_X, aeval_C, aeval_C, map_pow] at hx
  change D.b x i ^ _ * _ - _ = 0 at hx
  rw [hi, zero_pow (Nat.succ_ne_zero _), zero_mul, zero_sub, neg_eq_zero] at hx
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (aeval (f (D.a i)) (D.U i)) (Nat.succ_pos (D.n i))
  obtain ⟨g, hg, _⟩ := D.lift_at i (eq_zero_of_pow_eq_zero hx) z ((D.fibre_eq i z).mpr hz)
  exact ⟨g, hg.trans (sub_eq_zero.mp hi).symm⟩

lemma other (i j : ι) (hij : i ≠ j) (g : D.Model →ₐ[S] K) (hg : g D.x = f (D.a i)) :
    g (D.y j) = f (((D.disjoint i j hij).unit⁻¹).val * D.t j) := by
  apply mul_left_cancel₀ (D.move i j hij)
  have he := sub_eq_zero.mp ((D.solution_hom g).2.1 j)
  rw [hg] at he
  change D.b _ _ * g (D.y j) = _ at he
  rw [he, b, ← map_sub, ← map_mul, ← mul_assoc, (D.disjoint i j hij).mul_val_inv, one_mul]

def Projects (u : D.Model) (i : ι) (P : S[X]) : Prop :=
  ∀ (K : Type) [Field K] [Algebra S K] (g : D.Model →ₐ[S] K),
    g D.x = algebraMap S K (D.a i) → g u = aeval (g (D.y i)) P

lemma represents (u : D.Model) (i : ι) : ∃ P : S[X], D.Projects u i P := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
  have gen (j : Option ι) : ∃ P : S[X],
      D.Projects (Ideal.Quotient.mk D.ideal (MvPolynomial.X j)) i P := by
    cases j with
    | none =>
      refine ⟨C (D.a i), fun K _ _ g hg ↦ ?_⟩
      rw [aeval_C]
      exact hg
    | some j =>
      by_cases h : i = j
      · subst j
        exact ⟨X, fun _ _ _ g _ ↦ (aeval_X (g (D.y i))).symm⟩
      refine ⟨C (((D.disjoint i j h).unit⁻¹).val * D.t j), fun K _ _ g hg ↦ ?_⟩
      rw [aeval_C]
      exact D.other i j h g hg
  induction r using MvPolynomial.induction_on with
  | C s =>
    refine ⟨C s, fun _ _ _ g _ ↦ ?_⟩
    rw [aeval_C]
    exact g.commutes _
  | add a b ha hb =>
    obtain ⟨P, hP⟩ := ha
    obtain ⟨Q, hQ⟩ := hb
    refine ⟨P + Q, fun L _ _ g hg ↦ ?_⟩
    rw [map_add, map_add, map_add, hP L g hg, hQ L g hg]
  | mul_X a j ha =>
    obtain ⟨P, hP⟩ := ha
    obtain ⟨Q, hQ⟩ := gen j
    refine ⟨P * Q, fun L _ _ g hg ↦ ?_⟩
    rw [map_mul, map_mul, map_mul, hP L g hg, hQ L g hg]

lemma reduced_poly [Nontrivial S] (u : D.Model) (i : ι) :
    ∃ P : S[X], P.natDegree < (D.fibre i).natDegree ∧ D.Projects u i P := by
  obtain ⟨P, hP⟩ := D.represents u i
  refine ⟨P %ₘ (D.fibre i), natDegree_modByMonic_lt P (D.fibre_monic i) ?_, ?_⟩
  · intro h
    have hh := D.fibre_deg i
    rw [h, natDegree_one] at hh
    omega
  intro L _ _ g hg
  have hh := sub_eq_zero.mp ((D.solution_hom g).2.2 i)
  rw [hg] at hh
  exact (hP L g hg).trans (rem_eval ((D.fibre_eq i _).mpr hh)).symm

end Data
end ScottishTwenty.Critical
end
