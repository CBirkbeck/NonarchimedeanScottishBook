module
public import LocalPerfectoid.Questions.Q20.DiffSpan
import Mathlib.Tactic.Ring

/-! # Restriction of a weighted trace to a subset of the group -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Separation
open Finset TauCeti.Perfectoid Kummer

variable {G T : Type} [Group G] [CommRing T] [MulSemiringAction G T] {p : ℕ}
    [hp : Fact p.Prime]
local notation "I" => differences T
local notation "K" => conductor p T

def cutoff (y : G → T) (W : Finset G) (s : G) : T :=
  ∏ g ∈ W, (s • y g - g • y g)

theorem cutoff_one (y : G → T) (W : Finset G) :
    cutoff y W 1 = ∏ g ∈ W, (y g - g • y g) := by simp [cutoff]

theorem cutoff_mem (y : G → T) (W : Finset G) :
    cutoff y W 1 ∈ ∏ g ∈ W, I g := by
  classical
  rw [cutoff_one]
  induction W using Finset.induction_on with
  | empty => simp
  | @insert g W hg ih =>
    rw [prod_insert hg, prod_insert hg]
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_range_self _)) ih

lemma cutoff_zero (y : G → T) (W : Finset G) {s : G} (hs : s ∈ W) :
    cutoff y W s = 0 := Finset.prod_eq_zero hs (sub_self _)

omit hp in
lemma cutoff_error (y : G → T) (W : Finset G) (s : G) (x : T) :
    (cutoff y W 1) ^ p * x - (cutoff y W s) ^ p * (s • x) ∈ I s := by
  let r := Ideal.Quotient.mk (I s)
  have he (z : T) : r z = r (s • z) := Ideal.Quotient.eq.mpr
    (Ideal.subset_span (Set.mem_range_self z))
  have hf : r (cutoff y W 1) = r (cutoff y W s) := by
    rw [cutoff_one, cutoff, map_prod, map_prod]
    apply prod_congr rfl
    intro g _
    rw [map_sub, map_sub, he (y g)]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, hf, he x, sub_self]

variable [Fintype G] {S : Type} [CommRing S] [Algebra S T] [Algebra.IsInvariant S T G]
  (D : Data p S)

include D in
theorem cutoff_weight (y : G → T) (W : Finset G) : Weight p (cutoff y W) := by
  classical
  induction W using Finset.induction_on with
  | empty =>
    intro z
    obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := S) (G := G) _
      (Solvable.trace_fixed z)
    obtain ⟨b, hb⟩ := D.surj a
    have he := map_dvd (algebraMap S T) hb
    rw [map_natCast, map_sub, map_pow, ha] at he
    exact ⟨_, by simpa only [cutoff, prod_empty, one_pow, one_mul] using he⟩
  | @insert g W hg ih =>
    have hh := (ih.shift (y g)).add (ih.scalar (-(g • y g)))
    convert hh using 1
    funext s
    rw [cutoff, prod_insert hg, ← add_mul, sub_eq_add_neg]
    rfl

private lemma conductor.mul_pow {d z : T} (h : d * z ∈ K) (n : ℕ) (hn : 0 < n) :
    d ^ n * z ∈ K := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ, mul_assoc]
  exact (K).mul_mem_left _ h

include D in
lemma weighted [DecidableEq G] (y : G → T) (U : Finset G)
    (h : ∀ s ∈ U, ∀ z ∈ I s, cutoff y Uᶜ 1 * z ∈ K) :
    (U.card : T) * ((cutoff y Uᶜ 1) ^ p) ^ 2 ∈ K := by
  let f := cutoff y Uᶜ
  let d := f 1
  intro x
  have hv := cutoff_weight D y Uᶜ x
  have hr : Good p (p : T) (∑ s ∈ U, (f s) ^ p * (s • x)) := by
    convert hv using 1
    apply sum_subset (subset_univ _)
    intro s _ hs
    rw [show f s = 0 from cutoff_zero y Uᶜ (mem_compl.mpr hs), zero_pow hp.out.ne_zero, zero_mul]
  have he : d ^ p * ∑ s ∈ U, (d ^ p * x - (f s) ^ p * (s • x)) ∈ K := by
    rw [mul_sum]
    apply Ideal.sum_mem
    intro s hs
    exact conductor.mul_pow (h s hs _ (cutoff_error y Uᶜ s x)) _ hp.out.pos
  have hg : Good p (p : T) (d ^ p * ∑ s ∈ U, (d ^ p * x - (f s) ^ p * (s • x))) := by
    simpa only [mul_one] using he 1
  have hh := Good.add hp.out (dvd_refl _) hg
    (Good.mul (show Good p (p : T) (d ^ p) from ⟨d, by rw [sub_self]; exact dvd_zero _⟩) hr)
  rw [sum_sub_distrib, ← mul_add, sub_add_cancel, sum_const, nsmul_eq_mul] at hh
  change Good p (p : T) ((U.card : T) * (d ^ p) ^ 2 * x)
  convert hh using 1
  ring

end ScottishTwenty.Separation
end
