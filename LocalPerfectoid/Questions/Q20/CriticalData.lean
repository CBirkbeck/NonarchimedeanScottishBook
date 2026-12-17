module
public import LocalPerfectoid.Questions.Q20.CriticalLinear

/-! # Normalizing a tamely ramified polynomial at separated critical points -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical
open Polynomial Function

variable {S ι R : Type} [CommRing S] [Fintype ι] [CommRing R] [Algebra S R]

/-- The critical points are disjoint over the whole base. At point i
the ramification index is n i + 1, and t i is a root of the negative critical value. -/
structure Data (S ι : Type) [CommRing S] [Fintype ι] where
  F : S[X]
  monic : F.Monic
  a : ι → S
  t : ι → S
  n : ι → ℕ
  U : ι → S[X]
  branch : ∀ i, F = (X - C (a i)) ^ (n i + 1) * U i - C ((t i) ^ (n i + 1))
  disjoint : ∀ i j, i ≠ j → IsUnit (a i - a j)
  tame : ∀ i, IsUnit ((n i + 1 : ℕ) : S)
  regular : ∀ i, IsUnit ((U i).eval (a i))
  split : ∃ c : S, IsUnit c ∧ F.derivative = C c * ∏ i, (X - C (a i)) ^ n i

namespace Data
variable (D : Data S ι)
local notation "j" => algebraMap S R

def b (x : R) (i : ι) := x - j (D.a i)
def m (i : ι) := D.n i + 1
def δ (x : R) (i : ι) := (D.m i : R) * aeval x (D.U i) +
  D.b x i * aeval x (D.U i).derivative

def e (x : R) (y : ι → R) (i : ι) := D.b x i * y i - j (D.t i)
def h (x : R) (y : ι → R) (i : ι) := y i ^ D.m i - aeval x (D.U i)
def c (y : ι → R) (i : ι) := (D.m i : R) * y i ^ D.n i
def q (x : R) (y : ι → R) (i : ι) := D.b x i * D.h x y i - D.c y i * D.e x y i

lemma fact (x : R) (i : ι) : D.b x i ^ D.n i * D.δ x i = aeval x D.F.derivative := by
  rw [D.branch i]
  simp only [mul_zero, derivative_mul, derivative_pow, derivative_X, derivative_C,
    sub_zero, mul_one, Nat.add_sub_cancel, map_add, map_mul, map_sub, map_pow, map_natCast, aeval_X,
    aeval_C]
  unfold δ b m
  rw [pow_succ]
  ring

lemma sep (x : R) (i l : ι) (hil : i ≠ l) :
    IsCoprime (D.b x i ^ D.n i) (D.b x l ^ D.n l) := by
  apply IsCoprime.pow
  obtain ⟨a, ha⟩ := ((D.disjoint l i hil.symm).map (j)).exists_right_inv
  rw [map_sub] at ha
  exact ⟨a, -a, by unfold b; linear_combination ha⟩

lemma m_unit (i : ι) : IsUnit (D.m i : R) := by
  rw [← map_natCast (algebraMap S R)]
  exact (D.tame i).map _

lemma avoid (x : R) (i : ι) {P : Ideal R} (hP : P.IsMaximal) (hb : D.b x i ∈ P) :
    aeval x (D.U i) ∉ P := by
  intro hd
  have hv : aeval x (D.U i) - j ((D.U i).eval (D.a i)) ∈ P := by
    apply P.mem_of_dvd _ hb
    rw [← eval_map_apply, ← eval_map_algebraMap]
    exact sub_dvd_eval_sub _ _ _
  have hh : j ((D.U i).eval (D.a i)) ∈ P := by
    simpa only [sub_sub_cancel] using P.sub_mem hd hv
  exact hP.ne_top (P.eq_top_of_isUnit_mem hh ((D.regular i).map _))

lemma cover (x : R) (P : Ideal R) (hP : P.IsMaximal)
    (hd : aeval x D.F.derivative ∈ P) : ∃ i, D.δ x i ∉ P := by
  obtain ⟨c, hc, hf⟩ := D.split
  rw [hf, map_mul, aeval_C, map_prod] at hd
  have hcc : j c ∉ P := fun h ↦ hP.ne_top (P.eq_top_of_isUnit_mem h (hc.map _))
  obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp ((hP.isPrime.mem_or_mem hd).resolve_left hcc)
  rw [map_pow, map_sub, aeval_X, aeval_C] at hi
  have hb : D.b x i ∈ P := hP.isPrime.mem_of_pow_mem _ hi
  refine ⟨i, fun h ↦ D.avoid x i hP hb ?_⟩
  have hm : (D.m i : R) ∉ P := fun h ↦ hP.ne_top (P.eq_top_of_isUnit_mem h (D.m_unit i))
  apply Or.resolve_left _ hm
  exact hP.isPrime.mem_or_mem ((P.add_mem_iff_left (P.mul_mem_right _ hb)).mp h)

lemma coprime (x : R) (y : ι → R) (i : ι) {I : Ideal R} (hI : I ^ 2 = ⊥)
    (hh : D.h x y i ∈ I) : IsCoprime (D.b x i) (D.c y i) := by
  rw [← Ideal.isCoprime_span_singleton_iff, Ideal.isCoprime_iff_sup_eq]
  by_contra hf
  obtain ⟨P, hP, h⟩ := Ideal.exists_le_maximal _ hf
  have hb : D.b x i ∈ P := (le_trans le_sup_left h : Ideal.span {D.b x i} ≤ P)
    (Ideal.mem_span_singleton_self _)
  have hc : D.c y i ∈ P := (le_trans le_sup_right h : Ideal.span {D.c y i} ≤ P)
    (Ideal.mem_span_singleton_self _)
  have hh' : D.h x y i ∈ P := hP.isPrime.mem_of_pow_mem 2 (by rw [sq hI hh]; exact P.zero_mem)
  have hm : (D.m i : R) ∉ P := fun h ↦ hP.ne_top (P.eq_top_of_isUnit_mem h (D.m_unit i))
  have hy : y i ∈ P := hP.isPrime.mem_of_pow_mem (D.n i)
    ((hP.isPrime.mem_or_mem hc).resolve_left hm)
  have hpow : y i ^ D.m i ∈ P := P.pow_mem_of_mem hy _ (Nat.succ_pos _)
  exact D.avoid x i hP hb (by simpa only [Data.h, sub_sub_cancel] using P.sub_mem hpow hh')

omit [Algebra S R] in
lemma power {a z : R} (n : ℕ) (hz : z ^ 2 = 0) :
    (a + z) ^ (n + 1) = a ^ (n + 1)+ (↑(n + 1 : ℕ) : R) * a ^ n * z := by
  simpa only [Polynomial.eval_pow, eval_X, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
    eval_mul, eval_C] using eval_add_of_sq_eq_zero (X ^ (n + 1) : R[X]) a z hz

lemma compat (x : R) (y : ι → R) (i : ι) {I : Ideal R} (hI : I ^ 2 = ⊥)
    (he : D.e x y i ∈ I) : D.b x i ^ D.n i * D.q x y i = -aeval x D.F := by
  have hp := power (a := D.b x i * y i) (D.n i) (sq hI (I.neg_mem he))
  rw [show D.b x i * y i + -D.e x y i = j (D.t i) by unfold e; ring, mul_pow, mul_pow] at hp
  rw [D.branch i, map_sub, map_mul, map_pow, map_sub, aeval_X, aeval_C, aeval_C, map_pow, hp]
  unfold q h c m
  unfold b
  rw [pow_succ, pow_succ]
  ring

end Data
end ScottishTwenty.Critical
end
