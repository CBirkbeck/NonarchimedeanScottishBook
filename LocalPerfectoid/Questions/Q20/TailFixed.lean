module
public import LocalPerfectoid.Questions.Q20.Tail
public import LocalPerfectoid.Questions.Q20.OrbitTrace

/-! # Invariants and powers in the reduced sequence quotient -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tail
open Finset Kummer

variable {S T : Type} [CommRing S] [CommRing T] [Algebra S T] {p : ℕ}
    [hp : Fact p.Prime] (D : Data p S) (g : T →ₐ[S] T) (hg : ∀ x, g^[p] x = x)
    (hf : ∀ x, g x = x → ∃ a : S, x = algebraMap S T a)
local notation "j" => algebraMap S T
local notation "σ" => action p g.toRingHom

lemma injective (p : ℕ) [hp : Fact p.Prime] {x y : Fibre p T} (he : x ^ p = y ^ p) : x = y := by
  cases subsingleton_or_nontrivial (Fibre p T) with
  | inl h => exact h.elim _ _
  | inr h =>
    have := reduced p T
    have : CharP (Fibre p T) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (zero p)
    exact frobenius_inj _ p he

omit hp in
lemma fixed (p : ℕ) (x : ℕ → S) :
    action p g.toRingHom (red p (fun n ↦ j (x n))) = red p (fun n ↦ j (x n)) := by
  rw [action_red]; simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]

omit hp in
lemma congruent {x y : ℕ → T} (h : ∀ n, (p : T) ∣ x n - y n) : red p x = red p y :=
  Ideal.Quotient.eq.mpr (Ideal.le_radical (show x - y ∈ tailIdeal p T from ⟨0, fun n _ ↦ h n⟩))

omit hp in
include D in
lemma base (a : ℕ → S) :
    ∃ b : ℕ → S, (red p (fun n ↦ j (b n))) ^ p = red p (fun n ↦ j (a n)) := by
  choose b hb using fun n ↦ D.surj (a n)
  refine ⟨b, ?_⟩
  rw [← map_pow]
  apply Eq.symm
  apply congruent
  intro n
  have h := map_dvd j (hb n)
  rw [map_natCast, map_sub, map_pow] at h
  exact h

include hg in
lemma norm (x : T) : g (∏ i ∈ range p, g^[i] x) = ∏ i ∈ range p, g^[i] x := by
  rw [map_prod]
  let F (i : ℕ) := g^[i] x
  calc
    _ = ∏ i ∈ range p, F (i + 1) := by simp only [F, Function.iterate_succ_apply']
    _ = _ := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
      rw [hm, prod_range_succ, prod_range_succ' (fun i ↦ g^[i] x), show F (m + 1) = x from
        (congrArg F hm.symm).trans (hg x)]
      rfl

include D hg hf in
theorem invariants (x : Fibre p T) (hx : σ x = x) :
    ∃ b : Fibre p T, σ b = b ∧ b ^ p = x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  let U (i : ℕ) := fun n ↦ g^[i] (y n)
  choose a ha using fun n ↦ hf _ (norm g hg (y n))
  have he : (∏ i ∈ range p, U i) = fun n ↦ j (a n) := by
    ext n
    rw [Finset.prod_apply]
    exact ha n
  have he' : red p (fun n ↦ j (a n)) = (red p y) ^ p := by
    have h (i : ℕ) : red p (U i) = red p y :=
      (action_iterate p g.toRingHom y i).symm.trans (Function.iterate_fixed hx i)
    rw [← he, map_prod]
    simp only [h, prod_const, card_range]
  obtain ⟨c, hc⟩ := base D (T := T) a
  obtain ⟨b, hb⟩ := base D (T := T) c
  exact ⟨_, fixed g p b, hb.trans (injective p (hc.trans he'))⟩

end ScottishTwenty.Tail
end
