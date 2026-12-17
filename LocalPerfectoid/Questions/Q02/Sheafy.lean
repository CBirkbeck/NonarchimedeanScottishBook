module

public import LocalPerfectoid.Questions.Q02.LastIndex
public import LocalPerfectoid.Questions.Q02.AnnulusCriterion
public import LocalPerfectoid.Shared.MixedVanishing

/-!
# A stably uniform counterexample to locality of perfectoidness

We supply the completed annulus, both of its endpoint norms, the
restriction map and all monomial tests. This discharges the last
hypothesis in the two-root construction for every residue prime.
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

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- Choose the radius parameter d with d² = p² p^(1/p), together with
all its compatible p-power roots. -/
theorem endpoint_powers (hs : ‖(p : K)‖ < 1) :
    ∃ L : Powers K p, L.val 1 ^ 2 = (p : K) ^ 2 * scalarRoots K p 1 ∧ ‖L.val 1‖ < 1 := by
  let c := (p : K) ^ 2 * scalarRoots K p 1
  have R := radii hs
  have h : 0 < ‖c‖ ∧ ‖c‖ < 1 := by
    unfold c
    rw [norm_mul, norm_pow]
    exact ⟨mul_pos (pow_pos R.pos _) (R.pos.trans_le R.ra),
      (mul_le_of_le_one_right (sq_nonneg _) R.asm.le).trans_lt
        (pow_lt_one₀ R.pos.le hs (by decide))⟩
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < 2 by decide)
  rw [← hd, norm_pow] at h
  have hn : d ≠ 0 := fun he ↦ by simpa [he] using h.1
  have hsm : ‖d‖ < 1 := lt_of_not_ge (fun he ↦ h.2.not_ge (one_le_pow₀ he))
  let root (x : K) := (IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos).choose
  let x : ℕ → K := Nat.rec d (fun _ y ↦ root y)
  have hx (n : ℕ) : x (n + 1) ^ p = x n :=
    (IsAlgClosed.exists_pow_nat_eq (x n) (Fact.out : p.Prime).pos).choose_spec
  refine ⟨Powers.ofRoots p x hn hx, ?_⟩
  rw [Powers.ofRoots_one]
  exact ⟨hd, hsm⟩

theorem annulus [IsUltrametricDist F] [CompleteSpace F]
    (hs : ‖(p : K)‖ < 1) (f : GaussMap K M F)
    (T : circle p → Twist p (D f p))
    (hT : ∀ i, (T i).w = torus f p (fresh i.val) ∧ (T i).b = small f i) :
    Annulus f T := by
  obtain ⟨L, hL, hLsm⟩ := endpoint_powers hs
  let A : Model f p := ⟨⟨T, hT⟩, L, hL, hLsm, hs⟩
  let := complete f (circle p)
  let := ultra_prod (B := D f p) (C := D f p)
  let := A.bd.complete
  exact ⟨A.C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    A.bd.g, A.u, A.bd.outer, A.u_inner, A.u_unit, A.bd.injective,
    fun x ↦ norm_nonneg x.val.2, A.bd.outer_mul, A.bd.norm_eq, A.u_outer,
    ⟨A.triangular⟩, A.generated, fun i ↦ A.assigned_lift i 2,
    A.scale (target p), A.c (target p), A.test_power, (A.c_norm _).le, A.test_value,
    ↥(circle p), A.c, A.family, fun j ↦ (A.c_norm j).le, A.c_root, A.last⟩

/-- For every residue prime, the counterexample exists over every
complete algebraically closed nonarchimedean field of mixed characteristic. -/
theorem sheafy_over (hs : ‖(p : K)‖ < 1) :
    SheafyCounterexampleOver p K :=
  reduce_to_annulus hs (annulus hs)

/-- No chart hypotheses or field choices remain. -/
theorem sheafy_Cp (p : ℕ) [Fact p.Prime] :
    SheafyCounterexampleOver p ℂ_[p] :=
  sheafy_over (LocalPerfectoid.ScottishBook.norm_p_Complex_lt_one p)

/-- A single closed witness suffices for the negative answer to Question 2. -/
theorem sheafy_C3 : SheafyCounterexampleOver 3 ℂ_[3] :=
  sheafy_Cp 3

/-- In particular the construction works in residue characteristic two. -/
theorem sheafy_C2 : SheafyCounterexampleOver 2 ℂ_[2] :=
  sheafy_Cp 2

end ScottishBook.Question02.Toric
end
end
