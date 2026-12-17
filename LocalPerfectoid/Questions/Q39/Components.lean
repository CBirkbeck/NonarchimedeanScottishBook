module

public import TauCeti.RingTheory.Huber.Basic
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-! # Power-boundedness on minimal components of a noetherian Tate ring

Bounded representatives for powers modulo two ideals give bounded
representatives modulo their product. Induction handles any nilpotent
thickening. Completeness and closedness of ideals are unnecessary.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Intrinsic
open TauCeti TauCeti.Huber
open scoped Pointwise Topology

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  [IsTateRing B] {I J : Ideal B} {x : B}

private def Lifts (x : B) (I : Ideal B) : Prop :=
  ∃ y : ℕ → B, IsBounded (Set.range y) ∧ ∀ n, x ^ n - y n ∈ I

private theorem lifts_of_quotient (hx : IsPowerBounded (Ideal.Quotient.mk I x)) :
    Lifts x I := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := B)
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
  let q := Ideal.Quotient.mk I
  have hq : Continuous q := continuous_quot_mk
  have ho : IsOpenMap q := QuotientAddGroup.isOpenMap_coe
  have hr := P.isOpen_ringOfDefinition.mem_nhds P.ringOfDefinition.zero_mem
  have hU : q '' (P.ringOfDefinition : Set B) ∈ 𝓝 (0 : B ⧸ I) :=
    map_zero q ▸ ho.image_mem_nhds hr
  obtain ⟨k, hk⟩ := (isPowerBounded_iff.mp hx).exists_pow_mul_subset
    (hπ.map hq).isTopologicallyNilpotent hU
  have hy (n : ℕ) : ∃ y ∈ P.ringOfDefinition, q y = (q π) ^ k * (q x) ^ n :=
    hk (Set.mul_mem_mul (Set.mem_singleton _) (Set.mem_range_self n))
  choose y hy he using hy
  let u := (hπ.isUnit.pow k).unit
  refine ⟨fun n ↦ ↑u⁻¹ * y n,
    ((isBounded_singleton (↑u⁻¹ : B)).mul P.isBounded_ringOfDefinition).subset ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact Set.mul_mem_mul (Set.mem_singleton _) (hy n)
  intro n
  apply (Ideal.Quotient.eq_zero_iff_mem (I := I)).mp
  change q (x ^ n - ↑u⁻¹ * y n) = 0
  rw [map_sub, map_pow, map_mul, he, ← mul_assoc, ← map_pow q π k, ← map_mul]
  simp only [show (↑u⁻¹ : B) * π ^ k = 1 from u.inv_mul, map_one, one_mul, sub_self]

private theorem Lifts.mul (hi : Lifts x I) (hj : Lifts x J) : Lifts x (I * J) := by
  obtain ⟨y, hy, ei⟩ := hi
  obtain ⟨z, hz, ej⟩ := hj
  let S : Set B := ({1} ∪ ({x} * Set.range y)) ∪ Set.range y
  have hS : IsBounded S := ((isBounded_singleton _).union
    ((isBounded_singleton x).mul hy)).union hy
  let D := AddSubgroup.closure (S * Set.range z)
  have hD : IsBounded (D : Set B) := (hS.mul hz).addSubgroupClosure
  have hz' (a : B) (ha : a ∈ S) (m : ℕ) : a * z m ∈ D :=
    AddSubgroup.subset_closure (Set.mul_mem_mul ha (Set.mem_range_self _))
  have hy' (n : ℕ) : y n ∈ S := Or.inr (Set.mem_range_self _)
  have step (n m : ℕ) : ∃ b ∈ D, (x ^ n - y n) * x ^ m - b ∈ I * J := by
    induction n generalizing m with
    | zero =>
      rw [pow_zero]
      refine ⟨1 * z m - y 0 * z m, D.sub_mem (hz' _ (Or.inl (Or.inl rfl)) m)
        (hz' _ (hy' 0) m), ?_⟩
      rw [← sub_mul, ← mul_sub]
      exact Ideal.mul_mem_mul (by simpa using ei 0) (ej m)
    | succ n ih =>
      obtain ⟨b, hb, eb⟩ := ih (m + 1)
      have he : x * y n - y (n + 1) ∈ I := by
        rw [show x * y n - y (n + 1) = (x ^ (n + 1) - y (n + 1)) - x * (x ^ n - y n) by ring]
        exact I.sub_mem (ei _) (I.mul_mem_left _ (ei n))
      have hx : x * y n ∈ S :=
        Or.inl (Or.inr (Set.mul_mem_mul (Set.mem_singleton _) (Set.mem_range_self n)))
      refine ⟨b + (x * y n * z m - y (n + 1) * z m),
        D.add_mem hb (D.sub_mem (hz' _ hx m) (hz' _ (hy' _) m)), ?_⟩
      convert (I * J).add_mem eb (Ideal.mul_mem_mul he (ej m)) using 1
      ring
  choose b hb he using fun n ↦ step n 0
  refine ⟨fun n ↦ b n + y n, (hD.add hy).subset ?_, fun n ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact Set.add_mem_add (hb n) (Set.mem_range_self n)
  simpa only [pow_zero, mul_one, sub_sub, add_comm] using he n

private theorem Lifts.pow (hi : Lifts x I) (n : ℕ) : Lifts x (I ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    exact ⟨fun _ ↦ 0, isBounded_singleton_zero.subset (by simp), fun _ ↦ Submodule.mem_top⟩
  | succ n ih => rw [pow_succ]; exact ih.mul hi

omit [IsTopologicalRing B] [IsTateRing B] in
private theorem Lifts.bot (hi : Lifts x (⊥ : Ideal B)) : IsPowerBounded x := by
  obtain ⟨y, hy, he⟩ := hi
  exact isPowerBounded_iff.mpr (hy.subset (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, (sub_eq_zero.mp (Ideal.mem_bot.mp (he n))).symm⟩))

/-- Minimal components detect power-boundedness, even in the presence
of nilpotents and without separatedness or completeness. -/
theorem powerBounded_iff_minimal [IsNoetherianRing B] (x : B) :
    IsPowerBounded x ↔ ∀ p ∈ minimalPrimes B, IsPowerBounded (Ideal.Quotient.mk p x) := by
  classical
  refine ⟨fun hx p _ ↦ hx.quotientMk p, fun hx ↦ ?_⟩
  let s := (minimalPrimes.finite_of_isNoetherianRing B).toFinset
  have hprod (t : Finset (Ideal B)) (ht : ∀ p ∈ t, p ∈ minimalPrimes B) :
      Lifts x (∏ p ∈ t, p) := by
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Ideal.one_eq_top]
      exact ⟨fun _ ↦ 0, isBounded_singleton_zero.subset (by simp), fun _ ↦ Submodule.mem_top⟩
    | insert p t hp ih =>
      rw [Finset.prod_insert hp]
      exact (lifts_of_quotient (hx p (ht _ (Finset.mem_insert_self ..)))).mul
        (ih (fun q hq ↦ ht q (Finset.mem_insert_of_mem hq)))
  have hs : (∏ p ∈ s, p) ≤ nilradical B := by
    rw [nilradical, ← Ideal.sInf_minimalPrimes]
    apply le_sInf
    intro p hp
    have hps : p ∈ s := (Set.Finite.mem_toFinset _).mpr hp
    exact Ideal.prod_le_inf.trans (Finset.inf_le hps)
  obtain ⟨n, he⟩ := (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian _)).mpr hs
  have hh := (hprod s (by simp [s])).pow n
  rw [he] at hh
  exact hh.bot

end ScottishThirtyNine.Charts.Intrinsic
end
