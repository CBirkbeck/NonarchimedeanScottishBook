module

public import LocalPerfectoid.Questions.Q40.NodeRelative
public import LocalPerfectoid.Questions.Q40.GenericFibre
public import LocalPerfectoid.Questions.Q40.GenericPaths

/-!
# A perfectoid inverse limit with nodal models

The finite levels may have singularities modulo p. Only the rings at
the levels have to be p-torsion-free. In particular the maps between
them need not be flat at any of the nodes.
-/

@[expose] public section
noncomputable section

namespace ScottishForty.GoodReduction
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
open UniformSpace ScottishFive
open scoped nonZeroDivisors

theorem nodal_limit (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    [IsIntegralPerfectoid p R]
    (B : ℕ → Type) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    (hb : ∀ i, (p : B i) ∈ (B i)⁰) (hn : ∀ i, NodalCharts R (B i))
    (σ : ∀ i j : ℕ, i ≤ j → B i →+* B j) [DirectedSystem B (σ · · ·)]
    (hc : ∀ i j h r, σ i j h (algebraMap R (B i) r) = algebraMap R (B j) r)
    (hs : ∀ i (x : B i), ∃ (j : ℕ) (h : i ≤ j),
      Ideal.Quotient.mk (Ideal.span {(p : B j)}) (σ i j h x) ∈
        Algebra.adjoin R (Set.range fun z : B j ⧸ Ideal.span {(p : B j)} ↦ z ^ p)) :
    let L := DirectLimit B σ
    let D := AdicCompletion (Ideal.span {(p : L)}) L
    IsIntegralPerfectoid p D ∧ PerfectoidFibre p D ∧
    IsPerfectoidTateRing p (Completion (TateModel p L)) ∧
    Dense (⋃ i, Set.range (genericLevel p σ i)) ∧
    ∃ e : spa (completionPlus (genericPlus p L)) ≃ₜ
      {w : ∀ i, spa (genericPlus p (B i)) |
        ∀ i j (h : i ≤ j), genericTransition p σ i j h (w j) = w i},
      ∀ x i, (e x).val i = spaComap (genericLevel p σ i)
        (genericLevel_continuous p σ i) _ _ (genericLevel_plus p σ i) x := by
  obtain ⟨v,hv⟩ := ScottishTwenty.IntegralGlue.root_parameter p R R 1
  rw [pow_one] at hv
  have hD := perfectoid p R v hv B σ (fun i j h ↦ hc i j h v) hb
    (fun i ↦ (hn i).relative p v hv (integral_relative p v hv)) (by
      intro i x
      obtain ⟨j,h,hj⟩ := hs i x
      exact ⟨j,h,(adjoin_mod p R _).mpr hj⟩)
  have hf : PerfectoidFibre p
      (AdicCompletion (Ideal.span {(p : DirectLimit B σ)}) (DirectLimit B σ)) := by
    apply fibre
    rw [← map_natCast (algebraMap (DirectLimit B σ) (AdicCompletion _ _))]
    exact isRegular_iff_mem_nonZeroDivisors.mp
      (isRegular_iff_mem_nonZeroDivisors.mpr (regular σ p hb)).adicCompletion
  exact ⟨hD,hf,generic_perfectoid p _ (regular σ p hb) hf,generic_dense p σ,
    genericPaths p σ,genericPaths_apply p σ⟩

end ScottishForty.GoodReduction
end
