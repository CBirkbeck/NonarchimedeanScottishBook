module

public import LocalPerfectoid.Questions.Q20.FibreTest
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Int.GCD

/-! # Prime-power tests for fixed-point ideals -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Separation
open Function TauCeti TauCeti.Huber

variable {G T : Type} [Group G] [CommRing T] [MulSemiringAction G T] {p : ℕ}

/-- Inclusion of subgroups of a finite group can be tested on elements
of prime power order, by splitting each cyclic subgroup into primary parts. -/
theorem le_of_prime_powers [Finite G] {U V : Subgroup G}
    (h : ∀ g ∈ U, IsPrimePow (orderOf g) → g ∈ V) : U ≤ V := by
  suffices ∀ n : ℕ, ∀ g : G, orderOf g = n → g ∈ U → g ∈ V from
    fun g hg ↦ this _ g rfl hg
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_
  · intro q n hq hn g he hg
    exact h g hg ((isPrimePow_nat_iff _).mpr ⟨q, n, hq, hn, he.symm⟩)
  · intro g he
    exact ((orderOf_pos g).ne' he).elim
  · intro g he _
    rw [orderOf_eq_one_iff.mp he]
    exact V.one_mem
  · intro a b ha hb hab ih₁ ih₂ g he hg
    have hg₁ : g ^ b ∈ V := by
      apply ih₁ _ _ (U.pow_mem hg _)
      rw [orderOf_pow_of_dvd (by omega : b ≠ 0) (he.symm ▸ dvd_mul_left b a), he,
        Nat.mul_div_cancel _ (by omega : 0 < b)]
    have hg₂ : g ^ a ∈ V := by
      apply ih₂ _ _ (U.pow_mem hg _)
      rw [orderOf_pow_of_dvd (by omega : a ≠ 0) (he.symm ▸ dvd_mul_right a b), he,
        Nat.mul_div_cancel_left _ (by omega : 0 < a)]
    have heq : (1 : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b := by
      rw [← Nat.gcd_eq_gcd_ab, hab.gcd_eq_one, Nat.cast_one]
    have hpow : g ^ (1 : ℤ) ∈ V := by
      rw [heq, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      exact V.mul_mem (V.zpow_mem hg₂ _) (V.zpow_mem hg₁ _)
    rwa [zpow_one] at hpow

/-- The subgroup acting trivially modulo an ideal. The ideal need not be invariant. -/
def fixedModulo (G : Type) [Group G] [MulSemiringAction G T] (J : Ideal T) : Subgroup G where
  carrier := {g | ∀ x : T, x - g • x ∈ J}
  one_mem' := fun x ↦ by rw [one_smul, sub_self]; exact J.zero_mem
  mul_mem' := by
    intro g h hg hh x
    rw [mul_smul, ← sub_add_sub_cancel x (h • x)]
    exact J.add_mem (hh x) (hg (h • x))
  inv_mem' := by
    intro g hg x
    simpa only [smul_inv_smul, neg_sub] using J.neg_mem (hg (g⁻¹ • x))

lemma mem_fixedModulo {g : G} {J : Ideal T} :
    g ∈ fixedModulo G J ↔ differences T g ≤ J := by
  rw [differences, Ideal.span_le, Set.range_subset_iff]
  rfl

/-- Inverse image of the reduction of an ideal under Frobenius, written
in the original ring. -/
def preFrobIdeal (p : ℕ) [hp : Fact p.Prime] (J : Ideal T) (hJ : (p : T) ∈ J) : Ideal T where
  carrier := {x | x ^ p ∈ J}
  zero_mem' := by simp only [Set.mem_ofPred_eq, zero_pow hp.out.ne_zero]; exact J.zero_mem
  add_mem' := by
    intro a b ha hb
    change (a + b) ^ p ∈ J
    obtain ⟨c, hc⟩ := exists_add_pow_prime_eq hp.out a b
    rw [hc]
    exact J.add_mem (J.add_mem ha hb) (J.mul_mem_right _ (J.mul_mem_right _ (J.mul_mem_right _ hJ)))
  smul_mem' := by
    intro a b hb
    change (a * b) ^ p ∈ J
    rw [mul_pow]
    exact J.mul_mem_left _ hb

variable {t : T}

/-- The fixed-point ideal test for a single operator, modulo p and t. -/
def OperatorMod (p : ℕ) (t : T) (g : G) : Prop :=
  differences T g ≤ Ideal.span
    (insert (p : T) (insert t (Set.range (fun x : T ↦ (x - g • x) ^ p))))

lemma operatorMod_iff {g : G} :
    OperatorMod p t g ↔ ∀ J : Ideal T, (p : T) ∈ J → t ∈ J →
      (∀ x : T, (x - g • x) ^ p ∈ J) → ∀ x : T, x - g • x ∈ J := by
  constructor
  · intro h J hJ ht hx x
    have hle : differences T g ≤ J := by
      apply h.trans
      apply Ideal.span_le.mpr
      rintro _ (rfl | rfl | ⟨y, rfl⟩)
      · exact hJ
      · exact ht
      exact hx y
    exact hle (Ideal.subset_span (Set.mem_range_self x))
  intro h
  apply Ideal.span_le.mpr
  rintro _ ⟨x, rfl⟩
  exact h (Ideal.span (insert (p : T) (insert t (Set.range (fun x : T ↦ (x - g • x) ^ p)))))
    (Ideal.subset_span (Set.mem_insert _ _))
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    (fun y ↦ Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨y, rfl⟩))) x

lemma operatorMod_iff_subgroups [Fact p.Prime] :
    (∀ g : G, OperatorMod p t g) ↔ ∀ (J : Ideal T) (hJ : (p : T) ∈ J),
      t ∈ J → fixedModulo G (preFrobIdeal p J hJ) ≤ fixedModulo G J := by
  constructor
  · intro h J hJ ht g hg
    exact operatorMod_iff.mp (h g) J hJ ht hg
  intro h g
  exact operatorMod_iff.mpr fun J hJ ht hg ↦ h J hJ ht hg

/-- A Frobenius-closed family of fixed-point ideals need only be checked
on elements of prime power order. The prime may differ from p. -/
theorem operatorMod_iff_prime_powers [Finite G] [Fact p.Prime] :
    (∀ g : G, OperatorMod p t g) ↔ ∀ g : G, IsPrimePow (orderOf g) → OperatorMod p t g := by
  refine ⟨fun h g _ ↦ h g, fun h ↦ operatorMod_iff_subgroups.mpr fun J hJ ht ↦ ?_⟩
  exact le_of_prime_powers (fun g hg he ↦ operatorMod_iff.mp (h g he) J hJ ht hg)

lemma OperatorMod.of_conj {g h : G} (hg : OperatorMod p t g) (he : IsConj g h)
    (ht : ∀ u : G, u • t = t) : OperatorMod p t h := by
  obtain ⟨u, rfl⟩ := isConj_iff.mp he
  rw [operatorMod_iff] at hg ⊢
  intro J hJ htJ hw x
  let r := MulSemiringAction.toRingHom G T u
  have hJ' : (p : T) ∈ J.comap r := by rw [Ideal.mem_comap, map_natCast]; exact hJ
  have htJ' : t ∈ J.comap r := by change u • t ∈ J; rw [ht]; exact htJ
  have hk (y : T) : (y - g • y) ^ p ∈ J.comap r := by
    rw [Ideal.mem_comap, map_pow, map_sub]
    change (u • y - u • (g • y)) ^ p ∈ J
    simpa only [mul_smul, inv_smul_smul] using hw (u • y)
  have hh := hg (J.comap r) hJ' htJ' hk (u⁻¹ • x)
  rw [Ideal.mem_comap, map_sub] at hh
  change u • (u⁻¹ • x) - u • (g • (u⁻¹ • x)) ∈ J at hh
  rwa [smul_inv_smul, ← mul_smul, ← mul_smul] at hh

lemma OperatorMod.of_zpowers [Fact p.Prime] {g h : G} (hg : OperatorMod p t g)
    (he : Subgroup.zpowers g = Subgroup.zpowers h) : OperatorMod p t h := by
  rw [operatorMod_iff] at hg ⊢
  intro J hJ ht hw
  have hh : Subgroup.zpowers h ≤ fixedModulo G (preFrobIdeal p J hJ) :=
    Subgroup.zpowers_le.mpr hw
  rw [← he] at hh
  have hk : Subgroup.zpowers g ≤ fixedModulo G J :=
    Subgroup.zpowers_le.mpr (hg J hJ ht (Subgroup.zpowers_le.mp hh))
  rw [he] at hk
  exact Subgroup.zpowers_le.mp hk

section Lattice

variable {A B : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsTateRing A]
    [CommRing B] [Algebra A B] [MulSemiringAction G B] [SMulCommClass G A B]

/-- The induced group action on the integral closure of A° inside B. -/
@[instance_reducible]
def latticeAction (G A B : Type) [Group G] [CommRing A] [UniformSpace A]
    [IsTopologicalRing A] [IsTateRing A] [CommRing B] [Algebra A B]
    [MulSemiringAction G B] [SMulCommClass G A B] : MulSemiringAction G (plus A B) :=
  let v (s : G) := Tame.action (MulSemiringAction.toAlgHom A B s)
  { smul s z := v s z
    one_smul z := Subtype.ext (one_smul G z.val)
    mul_smul s t z := Subtype.ext (mul_smul s t z.val)
    smul_zero s := map_zero (v s)
    smul_add s := map_add (v s)
    smul_one s := map_one (v s)
    smul_mul s := map_mul (v s) }

/-- One fixed-point ideal inclusion on the integral closure. -/
def DifferenceAt (p : ℕ) {A : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A]
    [IsTateRing A] (w : powerBoundedSubring A) (B : Type) [CommRing B] [Algebra A B]
    [MulSemiringAction G B] [SMulCommClass G A B] (g : G) : Prop :=
  let u := fun x : plus A B ↦ x - Tame.action (MulSemiringAction.toAlgHom A B g) x
  Ideal.span (Set.range u) ≤ Ideal.span
    (insert (p : plus A B) (insert (parameter B w) (Set.range fun x ↦ u x ^ p)))

variable {w : powerBoundedSubring A}

theorem fibreTest_iff_prime_powers [Finite G] [Fact p.Prime] :
    FibreTest p G w B ↔ ∀ g : G, IsPrimePow (orderOf g) → DifferenceAt p w B g := by
  let _ := latticeAction G A B
  exact operatorMod_iff_prime_powers (G := G) (p := p) (t := parameter B w)

lemma DifferenceAt.of_conj {g h : G} (hg : DifferenceAt p w B g) (he : IsConj g h) :
    DifferenceAt p w B h := by
  let _ := latticeAction G A B
  exact OperatorMod.of_conj (g := g) (h := h) (t := parameter B w) (p := p) hg he
    (fun u ↦ (Tame.action (MulSemiringAction.toAlgHom A B u)).commutes w)

/-- It suffices to test one generator per conjugacy class of nontrivial
cyclic subgroups of prime power order. -/
theorem fibreTest_of_representatives [Finite G] [Fact p.Prime]
    (H : ∀ g : G, IsPrimePow (orderOf g) → ∃ a b : G, IsConj a b ∧
      Subgroup.zpowers b = Subgroup.zpowers g ∧ DifferenceAt p w B a) :
    FibreTest p G w B := by
  refine fibreTest_iff_prime_powers.mpr fun g hg ↦ ?_
  obtain ⟨a, b, hab, hbg, ha⟩ := H g hg
  let _ := latticeAction G A B
  exact OperatorMod.of_zpowers (g := b) (h := g) (t := parameter B w) (p := p)
    (ha.of_conj hab) hbg

end Lattice

end ScottishTwenty.Separation
end
