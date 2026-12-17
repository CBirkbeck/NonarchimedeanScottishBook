module

public import LocalPerfectoid.Questions.Q25.RankOrthogonal

/-! # The integral finiteness theorem from a generic rank comparison -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function TauCeti TauCeti.Huber TauCeti.MvPowerSeries
open _root_.MvPowerSeries

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    (hA : IsAffinoidAlgebra K A) {n : ℕ} (g : ↥(Disc.Tate (Fin n) K) →ₐ[K] A)

local notation "s" => supSeminorm K
local notation "T" => Disc.Tate (Fin n) K
local notation "r" => Ideal.Quotient.mk (topologicallyNilpotentIdeal A)
local notation "R" => Ideal.Quotient.mk (topologicallyNilpotentIdeal (Disc.Tate (Fin n) K))
local notation "ρ" => g.reductionMap isAffinoidAlgebra_tate hA

/-- The generic rank of the special fibre is at least the generic rank
in characteristic zero or p. This statement refers to ordinary linear
independence on the two rings. -/
def RankBound : Prop :=
  ∃ (I : Type) (_ : Fintype I) (z : I → CanonicalReduction A),
    Independent (ρ).toRingHom z ∧ ∀ w : Option I → A, ¬ Independent g.toRingHom w

variable [IsDomain A] (hi : Injective g) (hf : g.Finite)

include hi hf in
theorem domain (H : RankBound hA g) : IntegralGenerators g := by
  have hT : IsAffinoidAlgebra K T := isAffinoidAlgebra_tate
  obtain ⟨I, hI, z, hz, hd⟩ := H
  choose v hv using fun i ↦ Ideal.Quotient.mk_surjective (z i)
  have ho := orthogonal hA g v (by simpa only [hv] using hz)
  have hli : Independent g.toRingHom (fun i ↦ (v i : A)) := by
    intro c hc i
    have hle := ho c i
    change ∑ i, g (c i) * (v i : A) = 0 at hc
    rw [hc, supSeminorm_zero] at hle
    exact norm_le_zero_iff.mp hle
  obtain ⟨b, hb, hs⟩ := clear_all g.toRingHom hf hd _ hli
  obtain ⟨u, hu, -⟩ := EqualChar.normalise hT b
    (by rw [supSeminorm_eq_norm]; exact norm_pos_iff.mpr hb)
  let t : powerBoundedSubring T := ⟨u * b, mem_powerBoundedSubring.mpr
    (hT.isPowerBounded_iff_supSeminorm_le_one.mpr hu.le)⟩
  have hn : R t ≠ 0 := fun h ↦ hu.ge.not_gt
    (hT.mem_topologicallyNilpotentIdeal_iff_supSeminorm_lt_one.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have hr := (isRegular_iff_mem_nonZeroDivisors.mpr
    (EqualChar.regular_image hA g hi hf hn)).left
  rw [AlgHom.reductionMap_mk] at hr
  have hnorm (x : A) : s (g (u * b) * x) = s x := by
    have hh := EqualChar.isometric hA _ hr x
    rw [AlgHom.coe_powerBoundedMap] at hh
    exact hh
  let E (a : I → T) (x : A) := ∑ i, g (a i) * (v i : A) = g (u * b) * x
  apply pullback g E
  · simp [E]
  · intro a c x y h k
    simp only [E, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]
    exact congrArg₂ (· + ·) h k
  · intro c a x h
    change ∑ i, g (c * a i) * (v i : A) = _
    simp only [map_mul g c, mul_assoc, ← Finset.mul_sum]
    rw [show ∑ i, g (a i) * (v i : A) = _ from h, mul_left_comm]
  · intro a x y h k
    have he : g (u * b) * (x - y) = 0 := by rw [mul_sub, h.symm, k.symm, sub_self]
    have hs' := hnorm (x - y)
    rw [he, supSeminorm_zero] at hs'
    exact sub_eq_zero.mp (hA.supSeminorm_eq_zero_iff.mp hs'.symm).eq_zero
  · intro a x h hx
    rw [← hnorm x, ← show ∑ i, g (a i) * (v i : A) = _ from h]
    apply EqualChar.sum_le hA _ _ zero_le_one
    intro i
    have hl := hT.supSeminorm_map_le hA g (a i)
    rw [supSeminorm_eq_norm] at hl
    exact (hA.supSeminorm_mul_le _ _).trans
      ((mul_le_of_le_one_right (supSeminorm_nonneg _)
        (hA.isPowerBounded_iff_supSeminorm_le_one.mp
          (mem_powerBoundedSubring.mp (v i).property))).trans
          (hl.trans ((norm_le_pi_norm a i).trans hx)))
  · intro x hx
    obtain ⟨a, ha⟩ := hs (g u * x)
    have he : E a x := by
      unfold E
      rw [mul_comm u, map_mul, mul_assoc]
      exact ha
    refine ⟨a, he, (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i ↦ ?_)⟩
    exact (ho _ i).trans ((congrArg (supSeminorm K) he).trans (hnorm x) |>.trans_le hx)

end ScottishTwentyFive.Eventual.Stable
end
