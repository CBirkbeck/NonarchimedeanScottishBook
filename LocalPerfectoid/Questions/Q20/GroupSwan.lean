module
public import LocalPerfectoid.Questions.Q20.Geometric
public import LocalPerfectoid.Questions.Q20.SwanObject
public import LocalPerfectoid.Questions.Q20.UniversalSwan
public import Mathlib.RingTheory.Invariant.Basic

/-! # Lifting actions from geometrically transitive integral algebras -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordered
open Function

variable {A R S G : Type} [CommRing A] [CommRing R] [CommRing S] [Group G]
    [Algebra A R] [Algebra A S] [Algebra.IsIntegral A S]
    (hA : SwanSeminormal A) (hf : ∀ q : Ideal A, ∀ [q.IsPrime], PerfectField q.ResidueField)
    (hS : SwanSeminormal S)
    {j : R →ₐ[A] S} (hj : Subintegral j.toRingHom)

include hA hf hS hj in
theorem lift_action (hi : Injective (algebraMap A R))
    (u : G → R →ₐ[A] R) (ho : ∀ z, u 1 z = z)
    (hm : ∀ s t z, u (s * t) z = u s (u t z))
    (ht : ∀ (K : Type) [Field K] (f g : R →+* K),
      f.comp (algebraMap A R) = g.comp (algebraMap A R) →
      ∃ s : G, ∀ z, f z = g (u s z)) :
    Injective (algebraMap A S) ∧ ∃ (_ : MulSemiringAction G S),
      SMulCommClass G A S ∧ Algebra.IsInvariant A S G ∧ ∀ s c, s • j c = j (u s c) := by
  have := reduced_of_swan hA
  have := reduced_of_swan hS
  have hI : Injective (algebraMap A S) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    have he := hj.support (algebraMap A R a) ((j.commutes a).trans ha)
    obtain ⟨n, hn⟩ := he
    exact IsReduced.eq_zero _ ⟨n, hi (by rw [map_pow, hn, map_zero])⟩
  choose v hv using fun s ↦ hj.algebra_lift hS (j.comp (u s))
  have he (s : G) (c : R) : v s (j c) = j (u s c) := hv s c
  have hv₁ : (v 1).toRingHom = RingHom.id S := hj.unique _ _ fun c ↦ by
    change v 1 (j c) = j c
    rw [he, ho]
  have hv₂ (s t : G) : (v (s * t)).toRingHom = ((v s).comp (v t)).toRingHom :=
    hj.unique _ _ fun c ↦ by
      change v (s * t) (j c) = v s (v t (j c))
      rw [he, hm, he, he]
  let act : MulSemiringAction G S :=
    { smul s z := v s z
      one_smul z := DFunLike.congr_fun hv₁ z
      mul_smul s t z := DFunLike.congr_fun (hv₂ s t) z
      smul_zero s := map_zero (v s)
      smul_add s := map_add (v s)
      smul_one s := map_one (v s)
      smul_mul s := map_mul (v s) }
  refine ⟨hI, act, ⟨?_⟩, ⟨?_⟩, he⟩
  · intro s a z
    change v s (a • z) = a • v s z
    exact map_smul (v s) a z
  · intro z hz
    apply Descent.geometric hI hA hf
    intro K _ _ f g hfg
    obtain ⟨s, hs⟩ := ht K (f.comp j.toRingHom) (g.comp j.toRingHom) (RingHom.ext fun a ↦ by
      change f (j (algebraMap A R a)) = g (j (algebraMap A R a))
      rw [j.commutes]
      exact DFunLike.congr_fun hfg a)
    have H : f = g.comp (v s).toRingHom := hj.unique _ _ (fun c ↦ by
      change f (j c) = g (v s (j c))
      rw [he]
      exact hs c)
    exact (DFunLike.congr_fun H z).trans (congrArg g (hz s))

end ScottishTwenty.Ordered
end
