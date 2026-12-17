module
public import LocalPerfectoid.Questions.Q20.FibreExtension

/-! # The intrinsic universal property of a seminormalization map -/

@[expose] public section
noncomputable section
namespace ScottishTwenty

variable {C B : Type} [CommRing C] [CommRing B]

/-- Integrality and universal lifting into Swan-seminormal rings. -/
structure SwanMap (j : C →+* B) : Prop where
  integral : j.IsIntegral
  lift : ∀ {P : Type} [CommRing P], SwanSeminormal P → ∀ f : C →+* P,
    ∃ g : B →+* P, g.comp j = f
  unique : ∀ {P : Type} [CommRing P] [IsReduced P] (f g : B →+* P),
    (∀ c, f (j c) = g (j c)) → f = g

theorem Subintegral.swanMap {j : C →+* B} (h : Subintegral j) : SwanMap j :=
  ⟨h.integral, fun hs f ↦ (h.lift hs f).exists, fun f g ↦ h.unique f g⟩

theorem SwanMap.algebra_lift {A P : Type} [CommRing A] [CommRing P]
    [Algebra A C] [Algebra A B] [Algebra A P]
    {e : C →ₐ[A] B} (he : SwanMap e.toRingHom) (hs : SwanSeminormal P)
    (f : C →ₐ[A] P) : ∃ g : B →ₐ[A] P, ∀ c, g (e c) = f c := by
  obtain ⟨g, hg⟩ := he.lift hs f.toRingHom
  have hv (c : C) : g (e c) = f c := DFunLike.congr_fun hg c
  exact ⟨{g with commutes' := fun a ↦ by change g (algebraMap A B a) = _; rw
                                           [← e.commutes, hv, f.commutes]}, hv⟩

end ScottishTwenty
end
