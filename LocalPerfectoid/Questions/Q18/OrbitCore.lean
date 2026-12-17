module
public import LocalPerfectoid.Questions.Q18.Successive
public import LocalPerfectoid.Questions.Q18.Galois
public import LocalPerfectoid.Questions.Q18.ConnectedSplit

/-! # Surjectivity and connectedness for realized finite Galois sets -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Frames

open TauCeti CategoryTheory AlgebraicGeometry Opposite PreGaloisCategory
open TauCeti.Huber FiniteEtaleScheme Affinoid Patch
open scoped FintypeCatDiscrete

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000

attribute [local instance] Affinoid.topology Affinoid.tate Affinoid.uniformGroup
  Affinoid.module Affinoid.topRing Affinoid.comp Affinoid.t2 Affinoid.stable

variable {A Ω : Type} [CommRing A]

/-- Epimorphisms of finite covers induce surjections of adic spaces. -/
theorem adicMap_of_epi [UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A] (S : Pair A)
    {C D : CommAlgCat.FiniteEtale.{0} A} (u : C ⟶ D) [Epi u.op] :
    Function.Surjective (Affinoid.adicMap S u).left.hom.base := by
  apply (Chart.finite_surjective (S := chart S C) (T := chart S D)
    (s := Affinoid.lift S u) (lift_etale S u)).mpr
  change (Affinoid.lift S u).toRingHom.FaithfullyFlat
  rw [Affinoid.lift,Pair.finiteAlgebra.lift_toRingHom]
  have h := faithfully_finite (R := CommRingCat.of A) u
  let := u.hom.hom.toRingHom.toAlgebra
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr h.2.2

variable [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))]

/-- An inhabited transitive geometric fibre forces connectedness. -/
theorem connected_of_action (X : FiniteEtaleScheme (Spec (.of A)))
    (Y : ContAction FintypeCat.{0} (Aut (fiber x)))
    (e : (functorToContAction (fiber x)).obj X ≅ Y)
    (hne : Nonempty Y.obj.V) (h : ∀ a b : Y.obj.V, ∃ g, (Y.obj.ρ g).asHom a = b) :
    PreGaloisCategory.IsConnected X := by
  let F := fiber x
  let q : F.obj X ⟶ Y.obj.V := e.hom.hom.hom
  have hq : Function.Injective q := by
    have he (a : F.obj X) : e.inv.hom.hom (q a) = a :=
      congrArg (fun f ↦ f.hom.hom a) e.hom_inv_id
    exact Function.LeftInverse.injective he
  refine ⟨not_initial_of_inhabited F (e.inv.hom.hom hne.some), ?_⟩
  intro Z u hu hn
  obtain ⟨z⟩ := (not_initial_iff_fiber_nonempty F Z).mp hn
  have : IsIso (F.map u) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨ConcreteCategory.injective_of_mono_of_preservesPullback (F.map u), ?_⟩
    intro b
    obtain ⟨g,hg⟩ := h (q (F.map u z)) (q b)
    refine ⟨g.asIso.hom.app Z z,hq ?_⟩
    have hnat : F.map u (g.asIso.hom.app Z z) = g.asIso.hom.app X (F.map u z) :=
      (ConcreteCategory.congr_hom (g.asIso.hom.naturality u) z).symm
    rw [hnat]
    exact (ConcreteCategory.congr_hom (e.hom.hom.comm g) (F.map u z)).trans hg
  exact isIso_of_reflects_iso u F

theorem connected_of_equiv (D : CommAlgCat.FiniteEtale.{0} A)
    (Y : ContAction FintypeCat.{0} (Aut (fiber x)))
    (e : (equiv x).functor.obj (op D) ≅ Y)
    (hne : Nonempty Y.obj.V) (h : ∀ a b : Y.obj.V, ∃ g, (Y.obj.ρ g).asHom a = b) :
    ConnectedSpace (PrimeSpectrum D.obj) := by
  apply (isConnected_spec_obj_iff (.of A) D).mp
  rw [← finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor]
  exact connected_of_action x _ Y e hne h

end ScottishEighteen.Frames
end
