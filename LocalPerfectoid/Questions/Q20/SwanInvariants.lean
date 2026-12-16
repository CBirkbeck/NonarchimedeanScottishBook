module
public import LocalPerfectoid.Questions.Q20.ActionAny
public import LocalPerfectoid.Questions.Q20.FibreAction

/-! # Invariants after seminormalizing both rings -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.SwanObject
open Function Polynomial TauCeti TauCeti.Huber TauCeti.Perfectoid

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000

variable {A C D B E G : Type} [CommRing A] [CommRing C] [CommRing D] [CommRing B]
    [CommRing E] [Group G] [Algebra A C] [Algebra A D] [Algebra A B] [Algebra A E]
    [Algebra.IsIntegral A E] [MulSemiringAction G D]

/-- A faithful integral extension with one orbit per geometric fibre
descends to the same invariant description after seminormalization.
Neither degree invertibility nor reducedness of the initial rings is needed. -/
theorem invariant_change
    (j : C →ₐ[A] D) (hj : Injective j) (e : C →ₐ[A] B) (k : D →ₐ[A] E)
    (he : Subintegral e.toRingHom) (hk : Subintegral k.toRingHom)
    (hB : SwanSeminormal B) (hE : SwanSeminormal E)
    (hres : ∀ q : Ideal B, ∀ [q.IsPrime], PerfectField q.ResidueField)
    (hfix : ∀ (s : G) (c : C), s • j c = j c)
    (horb : ∀ (K : Type) [Field K] (f g : D →+* K),
      f.comp j.toRingHom = g.comp j.toRingHom → ∃ s : G, ∀ z, f z = g (s • z)) :
    ∃ (i : B →ₐ[A] E) (_ : MulSemiringAction G E) (_ : SMulCommClass G A E),
      Injective i ∧ (∀ x, (∀ s : G, s • x = x) ↔ x ∈ i.range) ∧
      (∀ (s : G) (d : D), s • k d = k (s • d)) ∧ (∀ c, i (e c) = k (j c)) := by
  have := reduced_of_swan hB
  have := reduced_of_swan hE
  obtain ⟨i,hi⟩ := SwanMap.algebra_lift (e := e) he.swanMap hE (k.comp j)
  have hi' (c : C) : i (e c) = k (j c) := hi c
  have hinj : Injective i := by
    apply SwanMap.injective (j := e) he.swanMap i.toRingHom
    intro c hc
    have hnil := hk.support (j c) ((hi' c).symm.trans hc)
    obtain ⟨n,hn⟩ := hnil
    exact ⟨n,hj (by rw [map_pow,map_zero];exact hn)⟩
  obtain ⟨act,hact⟩ := Solvable.swan_action G k.toRingHom hk.swanMap hE
  have hs (s : G) (d : D) : s • k d = k (s • d) := hact s d
  have hsi (s : G) (b : B) : s • i b = i b := by
    have h : (MulSemiringAction.toRingHom G E s).comp i.toRingHom = i.toRingHom :=
      he.unique _ _ (fun c ↦ by
        change s • i (e c) = i (e c)
        rw [hi',hs,hfix])
    exact DFunLike.congr_fun h b
  have hcomm : SMulCommClass G A E := by
    constructor
    intro s a x
    rw [Algebra.smul_def,Algebra.smul_def,smul_mul',←i.commutes,hsi]
  refine ⟨i,act,hcomm,hinj,?_,hs,hi'⟩
  intro x
  refine ⟨fun hx ↦ ?_,?_⟩
  · let : Algebra B E := i.toRingHom.toAlgebra
    have : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq fun a ↦ (i.commutes a).symm
    have : Algebra.IsIntegral B E := Algebra.IsIntegral.tower_top A
    apply Descent.geometric (A := B) (B := E) hinj hB hres
    intro K _ _ f g hfg
    have hv : (f.comp k.toRingHom).comp j.toRingHom = (g.comp k.toRingHom).comp j.toRingHom := by
      refine RingHom.ext fun c ↦ ?_
      change f (k (j c)) = g (k (j c))
      rw [←hi']
      exact DFunLike.congr_fun hfg (e c)
    obtain ⟨s,h⟩ := horb K _ _ hv
    have hh : f = g.comp (MulSemiringAction.toRingHom G E s) := hk.unique _ _ fun d ↦ by
      change f (k d) = g (s • k d)
      rw [hs]
      exact h d
    exact (DFunLike.congr_fun hh x).trans (congrArg g (hx s))
  · rintro ⟨b,rfl⟩ s
    exact hsi s b

end ScottishTwenty.SwanObject
end
