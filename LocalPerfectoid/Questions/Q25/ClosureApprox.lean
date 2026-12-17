module

public import LocalPerfectoid.Questions.Q25.ClosureContract

/-! # Passage of Frobenius estimates from finite extensions to geometric scalars -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Geometric

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid TensorProduct Scalar

section Algebra

variable {K C A B : Type} [NontriviallyNormedField K] [NontriviallyNormedField C]
    [NormedAlgebra K C] [CommRing A] [Algebra K A] [CommRing B] [Algebra C B]
    [Algebra K B] [IsScalarTower K C B]
    (f : A →ₐ[K] A) (g : B →ₐ[C] B) (q : A →ₐ[K] B) (he : ∀ a, q (f a) = g (q a))

omit [NormedAlgebra K C] [IsScalarTower K C B] in
include he in
theorem eq_iter (n : ℕ) (a : A) :
    q ((f.toRingHom ^ n) a) = (g.toRingHom ^ n) (q a) := by
  rw [RingHom.coe_pow, RingHom.coe_pow]
  exact (show Semiconj q f g from he).iterate_right n a

include he in
theorem eq_stage (L : IntermediateField K C) (x : L ⊗[K] A) :
    stage q L (extend L f x) = g (stage q L x) := by
  induction x using TensorProduct.inductionOn with
  | tmul l a =>
    rw [Scalar.extend, Algebra.TensorProduct.map_tmul, stage_tmul, stage_tmul,
      map_mul, g.commutes, he]
    rfl
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]

include he in
theorem error_stage (L : IntermediateField K C) (x y : L ⊗[K] A) (m p : ℕ) :
    stage q L (((extend L f).toRingHom ^ m) x - y ^ p) =
      (g.toRingHom ^ m) (stage q L x) - (stage q L y) ^ p := by
  rw [map_sub, alg_pow (stage q L) y p]
  exact congrArg (· - (stage q L y) ^ p)
    (eq_iter ((extend L f).restrictScalars K) g (stage q L) (eq_stage f g q he L) m x)

end Algebra

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Eventual Frobenius approximability at a given precision.
The predicate can encode a strict or non-strict inequality. -/
def Approx {A : Type} [CommRing A] [Algebra K A] (f : A →ₐ[K] A) (p : ℕ) (P : ℝ → Prop) : Prop :=
  ∀ x : A, supSeminorm K x ≤ 1 → ∃ m : ℕ, ∃ y : A, P (supSeminorm K ((f.toRingHom ^ m) x - y ^ p))

theorem transport {A C B : Type} [CommRing A] [Algebra K A]
    [NontriviallyNormedField C] [NormedAlgebra K C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C] [NormedCommRing B] [NormedAlgebra C B]
    [IsUltrametricDist B] [CompleteSpace B] [Algebra K B] [IsScalarTower K C B]
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra C B)
    (f : A →ₐ[K] A) (g : B →ₐ[C] B) (q : A →ₐ[K] B)
    (hd : Dense (finitePart (C := C) q : Set B))
    (hc : ∀ x : A →ₐ[K] C, (∀ a, ‖x a‖ ≤ supSeminorm K a) →
      ∃ y : B →ₐ[C] C, ∀ a, y (q a) = x a)
    (he : ∀ a, q (f a) = g (q a))
    (hq : ∀ a, supSeminorm C (q a) ≤ supSeminorm K a)
    (p : ℕ) (P : ℝ → Prop) (hP : ∀ a b, a ≤ b → P b → P a)
    (hε : ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ P ε)
    (H : ∀ L : IntermediateField K C, FiniteDimensional K L →
      Approx ((extend L f).restrictScalars K) p P) : Approx g p P := by
  intro z hz
  obtain ⟨ε, hε, hε', hPε⟩ := hε
  obtain ⟨u, hu, hu'⟩ := hd.exists_mem_open (U := {b | ‖z - b‖ < ε})
    (isOpen_lt (by fun_prop) continuous_const) ⟨z, by simp [hε]⟩
  obtain ⟨L, hL, x, rfl⟩ := (mem_finitePart (C := C) q u).mp hu
  have hx' : supSeminorm C (z - stage q L x) ≤ ε :=
    (hB.supSeminorm_le_norm _).trans (le_of_lt hu')
  have hx : supSeminorm K x ≤ 1 := by
    apply (stage_le hA hB q L hc x).trans
    rw [← sub_sub_cancel z (stage q L x), sub_eq_add_neg z]
    exact (hB.supSeminorm_add_le _ _).trans
      (max_le hz ((supSeminorm_neg _).le.trans (hx'.trans hε')))
  obtain ⟨m, y, hy⟩ := H L hL x hx
  refine ⟨m, stage q L y, ?_⟩
  have herr := contract_stage hA hB q hq L (((extend L f).toRingHom ^ m) x - y ^ p)
  rw [error_stage f g q he L] at herr
  have hm : supSeminorm C ((g.toRingHom ^ m) (z - stage q L x)) ≤ ε := by
    clear herr hy
    rw [RingHom.coe_pow]
    induction m with
    | zero => exact hx'
    | succ n ih => rw [iterate_succ_apply']; exact (hB.supSeminorm_map_le hB g _).trans ih
  rw [map_sub] at hm
  rw [← sub_add_sub_cancel _ ((g.toRingHom ^ m) (stage q L x))]
  apply hP _ _ (hB.supSeminorm_add_le _ _)
  rcases le_total (supSeminorm C ((g.toRingHom ^ m) z - (g.toRingHom ^ m) (stage q L x)))
      (supSeminorm C ((g.toRingHom ^ m) (stage q L x) - (stage q L y) ^ p)) with h|h
  · rw [max_eq_right h]
    exact hP _ _ herr hy
  · rw [max_eq_left h]
    exact hP _ _ hm hPε

end ScottishTwentyFive.Eventual.Geometric
end
