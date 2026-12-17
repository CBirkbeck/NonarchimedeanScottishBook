module
public import LocalPerfectoid.Questions.Q20.PrimeTest
public import Mathlib.RingTheory.Etale.StandardEtale

/-! # Actual finite étaleness on a principal open after deformation -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical
open Polynomial TauCeti TauCeti.Huber TauCeti.Perfectoid SwanObject

variable {R S : Type} [CommRing R] [CommRing S]

theorem etale_of_identity (F U V : S[X]) (hF : F.Monic)
    (h : derivative F * V + F * U = 1) : Algebra.Etale S (AdjoinRoot F) := by
  let P : StandardEtalePair S := ⟨F, hF, 1, V, U, 0, by rw [h, pow_zero]⟩
  have hm : P.HasMap (AdjoinRoot.root F) :=
    ⟨by change aeval _ F = 0; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self],
      by change IsUnit (aeval _ (1 : S[X])); rw [map_one]; exact isUnit_one⟩
  let f := P.lift (AdjoinRoot.root F) hm
  have hx : aeval P.X F = 0 := P.hasMap_X.1
  let g := AdjoinRoot.liftAlgHom F (Algebra.ofId S P.Ring) P.X hx
  have hf : f P.X = AdjoinRoot.root F := P.lift_X _ _
  have hg : g (AdjoinRoot.root F) = P.X := AdjoinRoot.liftAlgHom_root _ _ _ _
  let e : P.Ring ≃ₐ[S] AdjoinRoot F := AlgEquiv.ofAlgHom f g
    (AdjoinRoot.algHom_ext (by rw [AlgHom.comp_apply, hg, hf]; rfl))
    (P.hom_ext (by rw [AlgHom.comp_apply, hf, hg]; rfl))
  exact Algebra.Etale.of_equiv e

theorem RegularBranch.finite_etale {P : R[X]} (h : RegularBranch P) (hP : P.Monic) :
    ∃ d : R, IsRegular d ∧ ∀ (S : Type) [CommRing S] (f : R →+* S), IsUnit (f d) →
      Module.Finite S (AdjoinRoot (P.map f)) ∧ Algebra.Etale S (AdjoinRoot (P.map f)) := by
  obtain ⟨d, U, V, hd, he⟩ := h
  refine ⟨d, hd, fun S _ f hu ↦ ⟨(hP.map f).finite_adjoinRoot, ?_⟩⟩
  have h' := congrArg (Polynomial.map f) he
  rw [map_C, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map] at h'
  obtain ⟨z, hz⟩ := hu.exists_right_inv
  apply etale_of_identity _ (U.map f * C z) (V.map f * C z) (hP.map f)
  rw [← mul_assoc, ← mul_assoc, ← add_mul, mul_comm (derivative _), mul_comm (P.map f),
    add_comm, ← h', ← C_mul, hz, C_1]

/-- Here finite étaleness is asked only over the localization at one
nonzerodivisor. Neither the specialized equation nor the original finite
algebra has any separability or flatness condition. -/
theorem finite_iff_generically_etale (p : ℕ) [Fact p.Prime] (m : ℕ) :
    (∀ (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
      [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
      [IsPerfectoidTateRing p A] (w : powerBoundedSubring A)
      (hw : IsPseudoUniformizer (w : A)), FiniteCase p w hw) ↔
    ∀ (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
      [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
      [IsPerfectoidTateRing p A] (F : A[X]) (hF : F.Monic),
      F.natDegree.Prime → max m p < F.natDegree →
      ∀ d : A, IsRegular d →
        let R := Localization.Away d
        let B := AdjoinRoot (F.map (algebraMap A R))
        Module.Finite R B → Algebra.Etale R B →
        ∀ (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)),
          let : Module.Finite A (AdjoinRoot F) := hF.finite_adjoinRoot
          Statement p w hw (AdjoinRoot F) := by
  constructor
  · intro h A _ _ _ _ _ _ _ _ F hF _ _ _ _ R B _ _ w hw
    exact finite_iff_monic.mp (h A w hw) F hF
  intro h
  apply (finite_iff_prime_test p m).mpr
  intro A _ _ _ _ _ _ _ _ F hF hprime hn hr
  obtain ⟨d, hd, hbase⟩ := hr.finite_etale hF
  obtain ⟨hf, he⟩ := hbase (Localization.Away d) (algebraMap A _)
    (IsLocalization.Away.algebraMap_isUnit d)
  exact h A F hF hprime hn d hd hf he

end ScottishTwenty.Critical
end
