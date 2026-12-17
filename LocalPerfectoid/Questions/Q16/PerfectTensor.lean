module

public import LocalPerfectoid.Questions.Q16.OpenSite
public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.Affinoid

/-! # Completed tensor products in characteristic p

A common p-th root map extends from both factors by the universal
property of Huber's completed tensor. Commutation with Frobenius and
uniqueness of continuous extensions give a two-sided inverse.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti TauCeti.Huber TauCeti.AdicSpace TauCeti.Perfectoid CategoryTheory

variable {p : ℕ} [Fact p.Prime]

theorem perfect_tensor (A B C : Aff p) [Algebra A.R B.R] [Algebra A.R C.R]
    [IsAdicHom (algebraMap A.R B.R)] [IsAdicHom (algebraMap A.R C.R)] :
    PerfectRing (CompletedTensor A.R B.R C.R) p := by
  let D := CompletedTensor A.R B.R C.R
  let i := CompletedTensor.inl A.R B.R C.R
  let j := CompletedTensor.inr A.R B.R C.R
  rcases subsingleton_or_nontrivial D with hs | hn
  · exact ⟨Function.bijective_of_subsingleton _⟩
  have := i.domain_nontrivial
  have := j.domain_nontrivial
  have : CharP B.R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr B.zero
  have : CharP C.R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr C.zero
  have : CharP D p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast i, B.zero, map_zero])
  have := perfect_of_zero B
  have := perfect_of_zero C
  let φ := i.comp ((frobeniusEquiv B.R p).symm : B.R →+* B.R)
  let ψ := j.comp ((frobeniusEquiv C.R p).symm : C.R →+* C.R)
  have hφ : Continuous φ := (CompletedTensor.continuous_inl _ _ _).comp
    ((frobeniusEquiv B.R p).toEquiv.continuous_symm_iff.mpr (isOpenMap_frobenius p))
  have hψ : Continuous ψ := (CompletedTensor.continuous_inr _ _ _).comp
    ((frobeniusEquiv C.R p).toEquiv.continuous_symm_iff.mpr (isOpenMap_frobenius p))
  have h : φ.comp (algebraMap A.R B.R) = ψ.comp (algebraMap A.R C.R) := by
    apply RingHom.ext
    intro a
    obtain ⟨z, hz⟩ := (perfect_of_zero A).bijective_frobenius.2 a
    change z ^ p = a at hz
    rw [← hz]
    change i ((frobeniusEquiv B.R p).symm (algebraMap A.R B.R (z ^ p))) =
      j ((frobeniusEquiv C.R p).symm (algebraMap A.R C.R (z ^ p)))
    rw [map_pow (algebraMap A.R B.R), map_pow (algebraMap A.R C.R)]
    have h₁ (x : B.R) : (frobeniusEquiv B.R p).symm (x ^ p) = x :=
      (frobeniusEquiv B.R p).symm_apply_apply x
    have h₂ (x : C.R) : (frobeniusEquiv C.R p).symm (x ^ p) = x :=
      (frobeniusEquiv C.R p).symm_apply_apply x
    rw [h₁, h₂]
    exact RingHom.congr_fun (CompletedTensor.inl_comp_algebraMap A.R B.R C.R) z
  obtain ⟨w, ⟨hw, hi, hj⟩, _⟩ := CompletedTensor.existsUnique_lift φ ψ h hφ hψ
  have hF : Continuous (frobenius D p) := continuous_pow p
  have he : (frobenius D p).comp w = RingHom.id D := by
    apply CompletedTensor.hom_ext (f := (frobenius D p).comp w) (g := RingHom.id D)
      (hF.comp hw) continuous_id
    · rw [RingHom.comp_assoc, hi]
      exact RingHom.ext fun x ↦ (map_pow i ((frobeniusEquiv B.R p).symm x) p).symm.trans
        (congrArg i (frobeniusEquiv_symm_pow_p B.R p x))
    · rw [RingHom.comp_assoc, hj]
      exact RingHom.ext fun x ↦ (map_pow j ((frobeniusEquiv C.R p).symm x) p).symm.trans
        (congrArg j (frobeniusEquiv_symm_pow_p C.R p x))
  have hr : Function.RightInverse w (fun x ↦ x ^ p) := fun x ↦ RingHom.congr_fun he x
  have hl : Function.LeftInverse w (fun x ↦ x ^ p) := fun x ↦ (map_pow w x p).trans (hr x)
  exact ⟨hl.injective, hr.surjective⟩

end ScottishSixteen.Support.Perf
end
