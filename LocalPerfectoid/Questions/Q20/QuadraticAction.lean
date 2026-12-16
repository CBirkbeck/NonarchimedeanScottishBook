module
public import LocalPerfectoid.Questions.Q20.QuadraticSwap

/-! # The fixed ring of a quadratic Swan envelope -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Quadratic
open TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial Function

set_option maxHeartbeats 1000000

variable {A : Type} [CommRing A] {F : A[X]}

local notation "R" => AdjoinRoot F

/-- Subintegrality retains geometric transitivity even at the double-root locus.
No averaging operator is used to identify the ring of fixed elements. -/
theorem action (hF : F.Monic) (hd : F.natDegree = 2)
    (hA : SwanSeminormal A) (hf : ∀ q : Ideal A, ∀ [q.IsPrime], PerfectField q.ResidueField)
    {B : Type} [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    (hB : SwanSeminormal B) (j : R →ₐ[A] B) (hj : Subintegral j.toRingHom) :
    Injective (algebraMap A B) ∧ ∃ v : B →ₐ[A] B, (∀ z, v (v z) = z) ∧
      ∀ b : B, v b = b → ∃ a, b = algebraMap A B a := by
  have := reduced_of_swan hA
  have := reduced_of_swan hB
  have hr : Injective (algebraMap A R) :=
    AdjoinRoot.of.injective_of_monic_of_degree_pos hF
      (natDegree_pos_iff_degree_pos.mp (by omega))
  have hi : Injective (algebraMap A B) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨n,hn⟩ := hj.support (algebraMap A R a) ((j.commutes a).trans ha)
    exact IsReduced.eq_zero _ ⟨n,hr (by rw [map_pow,hn,map_zero])⟩
  obtain ⟨u,hu,ht⟩ := swap hF hd
  obtain ⟨v,hv⟩ := hj.algebra_lift hB (j.comp u)
  have he (c : R) : v (j c) = j (u c) := hv c
  refine ⟨hi,v,?_,?_⟩
  · have hv' : (v.comp v).toRingHom = RingHom.id B := hj.unique _ _ (fun c ↦ by
      change v (v (j c)) = j c
      rw [he,he,hu])
    exact fun z ↦ DFunLike.congr_fun hv' z
  intro b hb
  obtain ⟨a,ha⟩ := Descent.geometric hi hA hf b (by
    intro K _ _ f g hfg
    rcases ht K (f.comp j.toRingHom) (g.comp j.toRingHom) (RingHom.ext fun a ↦ by
      change f (j (algebraMap A R a)) = g (j (algebraMap A R a))
      rw [j.commutes]
      exact DFunLike.congr_fun hfg a) with h | h
    · exact DFunLike.congr_fun (hj.unique f g (fun c ↦ DFunLike.congr_fun h c)) b
    have H : f = g.comp v.toRingHom := hj.unique _ _ (fun c ↦ by
      change f (j c) = g (v (j c))
      rw [he]
      exact DFunLike.congr_fun h c)
    exact (DFunLike.congr_fun H b).trans (congrArg g hb))
  exact ⟨a,ha.symm⟩

end ScottishTwenty.Quadratic
end
