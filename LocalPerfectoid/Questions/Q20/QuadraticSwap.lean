module
public import LocalPerfectoid.Questions.Q20.VerticalAction
public import LocalPerfectoid.Questions.Q20.SmallDegree
import Mathlib.Tactic.Ring

/-! # Quadratic Swan envelopes without any condition on two -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Quadratic
open TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial Function

variable {A : Type} [CommRing A] {F : A[X]}

theorem relation (hF : F.Monic) (hd : F.natDegree = 2)
    {B : Type} [CommRing B] [Algebra A B] (x : B) :
    aeval x F = 0 ↔ x ^ 2 + algebraMap A B (F.coeff 1) * x + algebraMap A B (F.coeff 0) = 0 := by
  have hm := hF.coeff_natDegree
  rw [hd] at hm
  have h : F = C (F.coeff 0) + C (F.coeff 1) * X + X ^ 2 := by
    have H := F.as_sum_range_C_mul_X_pow
    rw [hd] at H
    simpa [Finset.sum_range_succ, hm] using H
  have e := congrArg (aeval x) h
  rw [e, map_add, map_add, map_mul, map_pow, aeval_C, aeval_C, aeval_X]
  ring_nf

local notation "R" => AdjoinRoot F
local notation "r" => AdjoinRoot.root F

theorem swap (hF : F.Monic) (hd : F.natDegree = 2) :
    ∃ u : R →ₐ[A] R, (∀ z, u (u z) = z) ∧
      ∀ (K : Type) [Field K] (f g : R →+* K),
        f.comp (algebraMap A R) = g.comp (algebraMap A R) →
        f = g ∨ f = g.comp u.toRingHom := by
  let t := algebraMap A R (F.coeff 1)
  let c := algebraMap A R (F.coeff 0)
  have h : r ^ 2 + t * r + c = 0 :=
    (relation hF hd r).mp (AdjoinRoot.eval₂_root F)
  have h' : aeval (-t - r) F = 0 := by
    rw [relation hF hd]
    change (-t - r) ^ 2 + t * (-t - r) + c = 0
    linear_combination h
  let u := AdjoinRoot.liftAlgHom F (Algebra.ofId A R) (-t - r) h'
  have hu : u r = -t - r := AdjoinRoot.liftAlgHom_root _ _ _ _
  have ht : u t = t := u.commutes _
  refine ⟨u, ?_, ?_⟩
  · have hh : u.comp u = AlgHom.id A R := by
      apply AdjoinRoot.algHom_ext
      change u (u r) = r
      rw [hu, map_sub, map_neg, ht, hu]
      ring
    exact fun z ↦ DFunLike.congr_fun hh z
  intro K _ f g e
  have hf := congrArg f h
  have hg := congrArg g h
  have h₁ : f t = g t := DFunLike.congr_fun e _
  have h₂ : f c = g c := DFunLike.congr_fun e _
  simp only [map_add, map_pow, map_mul, map_zero, h₁, h₂] at hf hg
  have hz : (f r - g r) * (f r - (-g t - g r)) = 0 := by
    linear_combination hf - hg
  rcases mul_eq_zero.mp hz with h₃ | h₃
  · exact Or.inl (AdjoinRoot.ringHom_ext e (sub_eq_zero.mp h₃))
  right
  apply AdjoinRoot.ringHom_ext
  · exact RingHom.ext fun a ↦ (DFunLike.congr_fun e a).trans (congrArg g (u.commutes a).symm)
  · change f r = g (u r)
    rw [hu, map_sub, map_neg]
    exact sub_eq_zero.mp h₃

end ScottishTwenty.Quadratic
end
