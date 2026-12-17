module
public import LocalPerfectoid.Questions.Q20.SplitList
public import Mathlib.RingTheory.Localization.BaseChange

/-! # Clearing denominator powers and lifting integrality from a principal open -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function Polynomial TauCeti.Huber

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {d : R}

theorem kill_away [IsReduced R] [IsLocalization.Away d S] {x : R}
    (h : algebraMap R S x = 0) : d * x = 0 := by
  obtain ⟨⟨_, n, rfl⟩, h⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers d) S _).mp h
  change d ^ n * x = 0 at h
  apply IsReduced.eq_zero
  exact ⟨n + 1, by rw [mul_pow, pow_succ' d, pow_succ x, mul_mul_mul_comm, h, mul_zero]⟩

theorem away_nontrivial [IsReduced R] [IsLocalization.Away d S] (hd : d ≠ 0) :
    Nontrivial S := by
  by_contra! h
  exact hd (by simpa using kill_away (d := d)
                 (show algebraMap R S 1 = 0 from Subsingleton.elim _ _))

theorem lift_integrality {O : Type} [CommRing O] [Algebra O R] [Algebra O S]
    [IsScalarTower O R S] [IsReduced R] [IsLocalization.Away d S]
    {x : R} (hx : IsIntegral O (algebraMap R S x)) (v : O)
    (hv : d ∣ algebraMap O R v) :
    IsIntegral O (algebraMap O R v * x) := by
  let y := algebraMap O R v * x
  have hy : IsIntegral O (algebraMap R S y) := by
    unfold y
    rw [map_mul, ← IsScalarTower.algebraMap_apply]
    exact (isIntegral_algebraMap).mul hx
  obtain ⟨F, hF, h⟩ := hy
  have hk : algebraMap R S (aeval y F) = 0 := by
    change (IsScalarTower.toAlgHom O R S) (aeval y F) = _
    rw [← aeval_algHom_apply]
    exact h
  refine ⟨X * F, monic_X.mul hF, ?_⟩
  change aeval y (X * F) = 0
  obtain ⟨w, hw⟩ := hv
  rw [map_mul, aeval_X]
  have he : y = (w * x) * d := by unfold y; rw [hw, mul_assoc, mul_comm d]
  exact (congrArg (fun z ↦ z * aeval y F) he).trans
    ((mul_assoc _ _ _).trans (by rw [kill_away (d := d) hk, mul_zero]))

variable [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R]
local notation "O" => powerBoundedSubring R
local notation "j" => algebraMap R S

theorem lattice_multiple (x : R) : ∃ u : Rˣ, (u : R) * x ∈ (O) := by
  obtain ⟨w, hw⟩ := exists_parameter R
  obtain ⟨n, hn⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent hw.isTopologicallyNilpotent
    ((isOpen_powerBoundedSubring R).mem_nhds (O).zero_mem) x
  exact ⟨(hw.isUnit.pow n).unit, mul_comm _ x ▸ hn⟩

theorem clear_one (d : R) [IsLocalization.Away d S] (x : S) :
    ∃ a : O, IsUnit (j a.val) ∧ ∃ y : O, j a.val * x = j y.val := by
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj d x
  obtain ⟨w, hw⟩ := exists_parameter R
  have H := (isOpen_powerBoundedSubring R).mem_nhds (O).zero_mem
  obtain ⟨i, hi⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent hw.isTopologicallyNilpotent H
    (d ^ n)
  obtain ⟨k, hk⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent hw.isTopologicallyNilpotent H b
  let t := (hw.isUnit.pow (i + k)).unit
  have h₁ : (t : R) * d ^ n ∈ (O) := by
    change (w : R) ^ (i + k) * d ^ n ∈ (O)
    rw [pow_add, mul_comm, ← mul_assoc]
    exact (O).mul_mem hi ((O).pow_mem w.property _)
  have h₂ : (t : R) * b ∈ (O) := by
    change (w : R) ^ (i + k) * b ∈ (O)
    rw [pow_add, mul_assoc, mul_comm _ b]
    exact (O).mul_mem ((O).pow_mem w.property _) hk
  refine ⟨⟨_, h₁⟩, ?_, ⟨_, h₂⟩, ?_⟩
  · change IsUnit (j ((t : R) * d ^ n))
    rw [map_mul, map_pow]
    exact (t.isUnit.map j).mul ((IsLocalization.Away.algebraMap_isUnit d).pow _)
  · change j ((t : R) * d ^ n) * x = j ((t : R) * b)
    rw [map_mul, map_pow, mul_assoc, mul_comm _ x, hb, map_mul]

theorem clear_list (d : R) [IsLocalization.Away d S] {ι : Type} [Finite ι] (x : ι → S) :
    ∃ a : O, IsUnit (j a.val) ∧ ∀ i, ∃ y : O, j a.val * x i = j y.val := by
  classical
  let := Fintype.ofFinite ι
  choose c hc ht using fun i ↦ clear_one d (x i)
  let a := ∏ i, c i
  refine ⟨a, ?_, fun i ↦ ?_⟩
  · change IsUnit (j ((O).subtype (∏ i, c i)))
    rw [map_prod, map_prod]
    exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one (fun i _ ↦ hc i)
  obtain ⟨y, hy⟩ := ht i
  obtain ⟨b, hb⟩ : c i ∣ a := Finset.dvd_prod_of_mem c (Finset.mem_univ _)
  exact ⟨b * y, by
    rw [hb, mul_comm (c i), Subring.coe_mul, Subring.coe_mul, map_mul, mul_assoc, hy, map_mul]⟩

end ScottishTwenty.Ordinary
end
