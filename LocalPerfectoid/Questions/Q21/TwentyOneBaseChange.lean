module
public import LocalPerfectoid.Questions.Q21.TwentyOneInclusions

/-! # Finite étaleness survives the branch pullback -/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.Gauss
open TauCeti TauCeti.Huber UniformSpace Polynomial

theorem change_etale {R S : Type*} [CommRing R] [CommRing S]
    [Nontrivial R] [Nontrivial S] [Algebra R S]
    [Module.Finite R S] [Module.Free R S] [Algebra.Etale R S]
    (p : ℕ) (z : R) (w : S) (h : algebraMap R S z = w) :
    letI := (change p z w (algebraMap R S) h).toAlgebra
    Module.Finite (Ramified p z) (Ramified p w) ∧ Module.Free (Ramified p z) (Ramified p w) ∧
      Algebra.Etale (Ramified p z) (Ramified p w) := by
  let F := change p z w (algebraMap R S) h
  let := F.toAlgebra
  have : IsScalarTower R (Ramified p z) (Ramified p w) :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := Ramified p z) (A := Ramified p w)
    (fun a ↦ (change_of p z w _ h a).symm)
  have hpo : Algebra.IsPushout R S (Ramified p z) (Ramified p w) := by
    let b := AdjoinRoot.basisXPowSubC (p + 1) z
    let d := AdjoinRoot.basisXPowSubC (p + 1) w
    refine ⟨IsBaseChange.of_lift_unique _ ?_⟩
    intro Q _ _ _ _ g
    refine ⟨d.constr S (fun i ↦ g (b i)), ?_, ?_⟩
    · apply b.ext
      intro i
      change d.constr S _ (change p z w _ h (b i)) = _
      rw [change_basis, d.constr_basis]
    · intro u hu
      apply d.ext
      intro i
      have hi := DFunLike.congr_fun hu (b i)
      change u (change p z w _ h (b i)) = _ at hi
      rw [change_basis] at hi
      rw [d.constr_basis]
      exact hi
  have := hpo.symm
  let e := Algebra.IsPushout.equiv R (Ramified p z) S (Ramified p w)
  exact ⟨Module.Finite.equiv e.toLinearEquiv, Module.Free.of_equiv e.toLinearEquiv,
    Algebra.Etale.of_equiv e⟩

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] (p : ℕ) (c : K)
    [hp : Fact p.Prime] [hc : Fact (‖c‖ < 1)]

theorem incl_etale (i j : ℕ) (h : i ≤ j)
    (he : letI := (Subring.inclusion (L_mono p c h)).toAlgebra
          Module.Finite (L p c i) (L p c j) ∧ Module.Free (L p c i) (L p c j) ∧
            Algebra.Etale (L p c i) (L p c j)) :
    letI := (incl p c i j h).toAlgebra
    Module.Finite (D p c i) (D p c j) ∧ Module.Free (D p c i) (D p c j) ∧
      Algebra.Etale (D p c i) (D p c j) := by
  let := (Subring.inclusion (L_mono p c h)).toAlgebra
  obtain ⟨_, _, _⟩ := he
  exact change_etale p (first p c i) (first p c j) rfl

end ScottishTwentyOne.Gauss
