module
public import LocalPerfectoid.Questions.Q20.FiniteCompletion
public import LocalPerfectoid.Questions.Q20.TamePrecision
import Mathlib.Tactic.Ring

/-! # Weighted traces separating the identity at one scale -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Separation
open Finset TauCeti.Perfectoid Kummer

variable {S T G : Type} [CommRing S] [CommRing T] [Group G] [Fintype G]
    [MulSemiringAction G T] {p : ℕ} [hp : Fact p.Prime]

/-- The ideal vanishing on the fixed points of a group element. -/
def differences (T : Type) [CommRing T] {G : Type} [Group G]
    [MulSemiringAction G T] (s : G) : Ideal T :=
  Ideal.span (Set.range (fun x : T ↦ x - s • x))

def Weight (p : ℕ) (f : G → T) : Prop :=
  ∀ x : T, Good p (p : T) (∑ g, f g ^ p * (g • x))

lemma Weight.add {f h : G → T} (hf : Weight p f) (hh : Weight p h) :
    Weight p (fun g ↦ f g + h g) := by
  intro x
  obtain ⟨b, hb⟩ := Good.add hp.out (dvd_refl _) (hf x) (hh x)
  refine ⟨b, (dvd_sub_left hb).mp ?_⟩
  rw [sub_sub_sub_cancel_right, ← sum_add_distrib, ← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  obtain ⟨y, hy⟩ := exists_add_pow_prime_eq hp.out (f i) (h i)
  rw [hy, ← add_mul, ← sub_mul, add_sub_cancel_left]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _

omit hp in
lemma Weight.scalar {f : G → T} (hf : Weight p f) (a : T) :
    Weight p (fun g ↦ a * f g) := by
  intro x
  simp only [mul_pow, mul_assoc, ← mul_sum]
  exact Good.mul ⟨a, by rw [sub_self]; exact dvd_zero _⟩ (hf x)

omit hp in
lemma Weight.shift {f : G → T} (hf : Weight p f) (a : T) :
    Weight p (fun g ↦ (g • a) * f g) := by
  intro x
  convert hf (a ^ p * x) using 1
  apply sum_congr rfl
  intro g _
  rw [mul_pow, smul_mul', smul_pow']
  ring

lemma Weight.kill {f : G → T} (hf : Weight p f) (s : G)
    {d : T} (hd : d ∈ differences T s) :
    ∃ u : G → T, Weight p u ∧ u 1 = d * f 1 ∧ u s = 0 ∧ ∀ g, f g = 0 → u g = 0 := by
  induction hd using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨x, rfl⟩ := ha
    exact ⟨_, (hf.shift x).add (hf.scalar (-(s • x))), by
      rw [one_smul, ← add_mul, ← sub_eq_add_neg],
      by rw [neg_mul, add_neg_cancel], fun g hg ↦ by rw [hg, mul_zero, mul_zero, add_zero]⟩
  | zero =>
    exact ⟨_, hf.scalar 0, rfl, zero_mul _, fun _ _ ↦ zero_mul _⟩
  | add a b ha hb ha' hb' =>
    obtain ⟨u, hu, he, hs, hz⟩ := ha'
    obtain ⟨v, hv, he', hs', hz'⟩ := hb'
    exact ⟨_, hu.add hv, by rw [he, he', add_mul], by rw [hs, hs', add_zero],
      fun g hg ↦ by rw [hz g hg, hz' g hg, add_zero]⟩
  | smul a b hb hb' =>
    obtain ⟨u, hu, he, hs, hz⟩ := hb'
    exact ⟨_, hu.scalar a, by rw [he, smul_eq_mul, mul_assoc], by rw [hs, mul_zero],
      fun g hg ↦ by rw [hz g hg, mul_zero]⟩

variable [Algebra S T] [Algebra.IsInvariant S T G] (D : Data p S)

include D in
/-- No division by the group order is needed. -/
theorem scaled (d : T) (hd : ∀ s : G, s ≠ 1 → d ∈ differences T s) (x : T) :
    Good p (p : T) ((d ^ (Fintype.card G - 1)) ^ p * x) := by
  classical
  have aux (U : Finset G) (hU : 1 ∉ U) :
      ∃ f : G → T, Weight p f ∧ f 1 = d ^ U.card ∧ ∀ g ∈ U, f g = 0 := by
    induction U using Finset.induction_on with
    | empty =>
      refine ⟨fun _ ↦ 1, ?_, by simp, by simp⟩
      intro z
      obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := S) (G := G) _
        (Solvable.trace_fixed z)
      obtain ⟨b, hb⟩ := D.surj a
      have he := map_dvd (algebraMap S T) hb
      rw [map_natCast, map_sub, map_pow, ha] at he
      exact ⟨_, by simpa only [one_pow, one_mul] using he⟩
    | @insert g U hg ih =>
      obtain ⟨f, hf, hf₁, hf'⟩ := ih (fun h ↦ hU (mem_insert_of_mem h))
      have hne : g ≠ 1 := fun h ↦ hU (by rw [← h]; exact mem_insert_self ..)
      obtain ⟨u, hu, hu₁, hug, hu'⟩ := hf.kill g (hd g hne)
      refine ⟨u, hu, by rw [hu₁, hf₁, card_insert_of_notMem hg, pow_succ'], ?_⟩
      intro s hs
      rcases mem_insert.mp hs with rfl | hs
      · exact hug
      exact hu' _ (hf' _ hs)
  obtain ⟨f, hf, hf₁, hf'⟩ := aux (univ.erase 1) (notMem_erase _ _)
  have he := hf x
  rw [sum_eq_single 1, hf₁, card_erase_of_mem (mem_univ _), card_univ, one_smul] at he
  · exact he
  · intro g hg hg'
    rw [hf' g (mem_erase.mpr ⟨hg', hg⟩), zero_pow hp.out.ne_zero, zero_mul]
  · exact fun h ↦ (h (mem_univ _)).elim

/-- A common element in the fixed-point ideals, at one specified precision.
The group may be nonsolvable and its order may be divisible by p. -/
def Separated (p : ℕ) (G T : Type) [Group G] [Fintype G] [CommRing T]
    [MulSemiringAction G T] : Prop :=
  ∃ d : T, ((d ^ (Fintype.card G - 1)) ^ p) ^ 2 ∣ (p : T) ∧ ∀ g : G, g ≠ 1 → d ∈ differences T g

include D in
/-- Clearing the finite loss by the scaled precision lemma. -/
theorem Separated.roots {B : Type} [CommRing B] [Algebra T B] [IsIntegrallyClosedIn T B]
    (hu : IsUnit (p : B)) (h : Separated p G T) : ∀ x : T, ∃ y : T, (p : T) ∣ x - y ^ p := by
  obtain ⟨d, hd, hs⟩ := h
  let c := d ^ (Fintype.card G - 1)
  let j := algebraMap S T
  let a := j (D.t 1)
  have hc : IsUnit (algebraMap T B c) := by
    apply isUnit_of_dvd_unit _ hu
    rw [← map_natCast (algebraMap T B)]
    exact map_dvd _
      (((dvd_pow_self c hp.out.ne_zero).trans (dvd_pow_self _ (by decide : 2 ≠ 0))).trans hd)
  have ha : a ^ 2 ∣ (p : T) := by
    have ht := map_dvd j (D.t_dvd 1)
    rw [map_pow, map_natCast, pow_one] at ht
    exact (pow_dvd_pow _ hp.out.two_le).trans ht
  have hca : c ^ p * a ∣ (p : T) := by
    have hu' : IsUnit (algebraMap T B (c ^ p * a)) := by
      rw [map_mul, map_pow]
      exact (hc.pow p).mul (Tame.regular D j hu 1)
    apply (IsIntegrallyClosedIn.pow_dvd_pow_iff (by decide : 2 ≠ 0) hu').mp
    rw [mul_pow, sq (p : T)]
    exact mul_dvd_mul hd ha
  apply Split.change_precision (u := j (D.t (1 + 1))) (dvd_refl _) _ (p ^ 1)
  · rw [← map_pow, D.roots, ← map_pow, ← map_natCast j]
    exact map_dvd _ (D.dvd_t 1)
  rw [← map_pow, D.roots]
  intro x
  obtain ⟨b, hb⟩ := scaled D d hs x
  exact Tame.unscale (B := B) c a x hc ⟨b, hca.trans hb⟩

end ScottishTwenty.Separation
end
