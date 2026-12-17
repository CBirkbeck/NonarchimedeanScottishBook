module
public import LocalPerfectoid.Questions.Q20.DiffTrace
public import Mathlib.GroupTheory.Coset.Card

/-! # A conductor induction for arbitrary finite groups of order prime to p -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Separation
open Finset TauCeti.Perfectoid Kummer

variable {G T : Type} [Group G] [Fintype G] [CommRing T] [MulSemiringAction G T]
    {p : ℕ} [hp : Fact p.Prime]
local notation "I" => differences T
local notation "K" => conductor p T

private lemma cutoff_factor [DecidableEq G] (y : G → T) (U : Finset G)
    (s : G) (hs : s ∉ U) : y s - s • y s ∣ cutoff y Uᶜ 1 := by
  rw [cutoff_one]
  exact dvd_prod_of_mem _ (mem_compl.mpr hs)

private lemma factor_square {d a : T} (ha : a ∣ d) (he : d * a ∈ K) :
    (d ^ p) ^ 2 ∈ K := by
  apply (K).mem_of_dvd _ he
  rw [← pow_mul]
  exact (mul_dvd_mul (dvd_refl _) ha).trans (by
    rw [← sq]
    exact pow_dvd_pow _ (by have := hp.out.two_le; omega))

omit [Fintype G] in
private lemma piece (s : G) (z : T) : z - s • z ∈ I s :=
  Ideal.subset_span (Set.mem_range_self z)

variable {S : Type} [CommRing S] [Algebra S T] [Algebra.IsInvariant S T G]
    (D : Data p S) (hn : IsUnit (Fintype.card G : T))

include D hn in
private theorem cutoff_square [DecidableEq G] (y : G → T) (U : Finset G) (ho : 1 ∈ U)
    (h : ∀ s ∈ U, ∀ z ∈ I s, cutoff y Uᶜ 1 * z ∈ K) :
    ((cutoff y Uᶜ 1) ^ p) ^ 2 ∈ K := by
  by_cases hm : ∀ s ∈ U, ∀ t ∈ U, s * t ∈ U
  · by_cases hi : ∀ s ∈ U, s⁻¹ ∈ U
    · let H : Subgroup G := {
        carrier := U
        one_mem' := ho
        mul_mem' := fun hs ht ↦ hm _ hs _ ht
        inv_mem' := fun hs ↦ hi _ hs }
      have hd : U.card ∣ Fintype.card G := by
        have he : Nat.card H = U.card := Nat.card_eq_finsetCard U
        rw [← he, ← Nat.card_eq_fintype_card]
        exact Subgroup.card_subgroup_dvd_card H
      have hu := isUnit_of_dvd_unit (Nat.cast_dvd_cast (α := T) hd) hn
      have hw := weighted D y U h
      simpa only [← mul_assoc, hu.val_inv_mul, one_mul] using
        (K).mul_mem_left (hu.unit⁻¹).val hw
    push Not at hi
    obtain ⟨s, hs, hs'⟩ := hi
    apply factor_square (cutoff_factor y U _ hs')
    apply h s hs
    simpa only [smul_inv_smul, neg_sub] using
      (I s).neg_mem (piece s (s⁻¹ • y s⁻¹))
  push Not at hm
  obtain ⟨s, hs, t, ht, hst⟩ := hm
  apply factor_square (cutoff_factor y U _ hst)
  rw [mul_smul, ← sub_add_sub_cancel (y (s * t)) (t • y (s * t)) (s • t • y (s * t)), mul_add]
  exact (K).add_mem (h t ht _ (piece _ _)) (h s hs _ (piece _ _))

include D hn in
/-- The test uses one ideal for each element of the group. No freeness,
finiteness of the module, or solvability hypothesis is needed. -/
theorem roots_iff : (∀ x : T, Good p (p : T) x) ↔ Saturated p G T := by
  classical
  refine ⟨saturated_of_roots, fun h ↦ ?_⟩
  have hU (U : Finset G) (ho : 1 ∈ U) : (∏ g ∈ Uᶜ, I g) ≤ K := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      apply prod_le h p_mem_conductor
      intro y
      rw [← cutoff_one]
      apply cutoff_square D hn y U ho
      intro s hs z hz
      by_cases he : s = 1
      · subst s
        have hb : I (1 : G) ≤ (⊥ : Ideal T) := by
          apply Ideal.span_le.mpr
          rintro _ ⟨x, rfl⟩
          simp
        rw [show z = 0 from hb hz, mul_zero]
        exact (K).zero_mem
      have hh := ih (U.erase s) (erase_ssubset hs) (mem_erase.mpr ⟨Ne.symm he, ho⟩)
      rw [compl_erase, prod_insert (show s ∉ Uᶜ from fun f ↦ (mem_compl.mp f) hs), mul_comm] at hh
      exact hh (Ideal.mul_mem_mul (cutoff_mem y Uᶜ) hz)
  have h₁ : (1 : T) ∈ K := hU univ (mem_univ _) (by simp)
  intro x
  simpa only [one_mul] using h₁ x

end ScottishTwenty.Separation
end
