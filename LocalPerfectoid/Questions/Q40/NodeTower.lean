module

public import LocalPerfectoid.Questions.Q40.NodeChain
public import LocalPerfectoid.Questions.Q40.NodalLimit

/-!
# The perfectoid limit of the nodal power tower

The finite stages are the actual rings with equation `xy = q i`.
We deduce the nodal charts, torsion-freeness and the special fibre
factorization for the explicit monomial maps.
-/

@[expose] public section
noncomputable section
namespace ScottishForty.Node
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
open UniformSpace ScottishFive GoodReduction
open scoped nonZeroDivisors

variable {R : Type} [CommRing R] (p : ℕ)

theorem charts (t : R) : NodalCharts R (Ring t) := by
  refine ⟨Ring t, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_⟩
  intro m hm
  refine ⟨1, fun h ↦ hm.ne_top (m.eq_top_iff_one.mpr h), Or.inr ?_⟩
  exact ⟨R, inferInstance, inferInstance, inferInstance, t, inferInstance, inferInstance,
    inferInstance, inferInstance, Algebra.Smooth.of_isLocalization_Away 1⟩

theorem regular (hr : (p : R) ∈ R⁰) (t : R) : (p : Ring t) ∈ (Ring t)⁰ := by
  apply mem_nonZeroDivisors_iff_right.mpr
  intro z hz
  apply smul_cancel t (isRegular_iff_mem_nonZeroDivisors.mpr hr)
  rw [smul_zero, Algebra.smul_def (p : R) z, map_natCast, mul_comm]
  exact hz

variable (q u : ℕ → R) (d : ∀ i : ℕ, q i = u i * q (i + 1) ^ p)

/-- The completed integral colimit, its generic fibre and the adic cone. -/
def HasLimit [Fact p.Prime] : Prop :=
  let B := Stage q
  let σ := transition p q u d
  let L := DirectLimit B σ
  let D := AdicCompletion (Ideal.span {(p : L)}) L
  IsIntegralPerfectoid p D ∧ PerfectoidFibre p D ∧
  IsPerfectoidTateRing p (Completion (TateModel p L)) ∧
  Dense (⋃ i, Set.range (genericLevel p σ i)) ∧
  ∃ e : spa (completionPlus (genericPlus p L)) ≃ₜ
    {w : ∀ i, spa (genericPlus p (B i)) |
      ∀ i j (h : i ≤ j), genericTransition p σ i j h (w j) = w i},
    ∀ x i, (e x).val i = spaComap (genericLevel p σ i)
      (genericLevel_continuous p σ i) _ _ (genericLevel_plus p σ i) x

theorem tower [Fact p.Prime] [IsIntegralPerfectoid p R] (hr : (p : R) ∈ R⁰) :
    HasLimit p q u d := by
  apply nodal_limit p R (Stage q) (fun i ↦ regular p hr (q i)) (fun i ↦ charts (q i))
    (transition p q u d) (fun i j h ↦ (chain p q u d i j h).commutes)
  intro i a
  refine ⟨i + 1, Nat.le_succ i, (adjoin_mod p R _).mp ?_⟩
  refine ⟨step p q u d i a, step_adjoin p q u d i a, ?_⟩
  unfold transition
  rw [chain_step]
  change _ ∣ step p q u d i a - step p q u d i a
  rw [sub_self]
  exact dvd_zero _

end ScottishForty.Node
end
