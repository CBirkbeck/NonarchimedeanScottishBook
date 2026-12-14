module

public import LocalPerfectoid.Questions.Q02.LastIndex
public import LocalPerfectoid.Shared.MixedVanishing

/-!
# A stably uniform counterexample to locality of perfectoidness

We supply the completed annulus, both of its endpoint norms, the
restriction map and all monomial tests. This discharges the last
hypothesis in the signed construction.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Toric
open LocalPerfectoid.Sparse Carry

variable {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
    {e : GaussMap K M F} {p : ℕ} [Fact p.Prime]

attribute [local instance] alg

attribute [local instance] Boundary.alg

variable [IsAlgClosed K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

set_option maxHeartbeats 2800000 in
theorem annulus [IsUltrametricDist F] [CompleteSpace F]
    (hs : ‖(p:K)‖ < 1) (f : GaussMap K M F)
    (T : circle p → Twist p (D f p))
    (hT : ∀ i, (T i).w = torus f p (fresh i.val) ∧ (T i).b = small f i) :
    Annulus f T := by
  have h0 : scalarRoots K p 0 ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let L := Powers.ofRoots p (scalarRoots K p) h0 (scalarRoots_step K)
  have hL : L.val 1 = p := Powers.ofRoots_one p (scalarRoots K p) h0 (scalarRoots_step K)
  let A : Model f p := ⟨⟨T,hT⟩,L,hL,hs⟩
  let := complete f (circle p)
  let := ultra_prod (B := D f p) (C := D f p)
  let := A.bd.complete
  exact ⟨A.C,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    A.bd.g,A.u,A.bd.outer,A.u_inner,A.u_unit,A.bd.injective,
    fun x => norm_nonneg x.val.2,A.bd.outer_mul,A.bd.norm_eq,A.u_outer,
    ⟨A.triangular⟩,A.generated,fun i => A.assigned_lift i 1,
    A.scale (target p),A.c (target p),A.test_power,(A.c_norm _).le,A.test_value,
    ↥(circle p),A.c,A.family,fun j => (A.c_norm j).le,A.c_root,A.last⟩

/-- For every odd residue prime, the counterexample exists over every
complete algebraically closed nonarchimedean field of mixed characteristic. -/
theorem sheafy_over (hp3 : 3 ≤ p) (hs : ‖(p:K)‖ < 1) :
    SheafyCounterexampleOver p K :=
  reduce_to_annulus hp3 hs (annulus hs)

/-- No chart hypotheses or field choices remain. -/
theorem sheafy_Cp (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    SheafyCounterexampleOver p ℂ_[p] :=
  sheafy_over hp3 (LocalPerfectoid.ScottishBook.norm_p_Complex_lt_one p)

/-- A single closed witness suffices for the negative answer to Question 2. -/
theorem sheafy_C3 : SheafyCounterexampleOver 3 ℂ_[3] :=
  sheafy_Cp 3 le_rfl

end ScottishBook.Question02.Toric
end
end
