module
public import LocalPerfectoid.Questions.Q25.AffineSquare
public import TauCeti.RingTheory.Huber.Pair.Finite.MonicRelation

/-! # Finite morphisms over nested affinoid opens -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local Descent

set_option maxHeartbeats 2200000

namespace AffineOpen

variable {X Y : PreAdicSpace.{0}}

/-- Over a strongly noetherian affinoid subdomain with full affinoid
preimage the map is finite and the ring is the algebraic base change. -/
theorem preimage_finite (a b : AffineOpen Y) (u v : AffineOpen X)
    (l : b.A ⟶ a.A) (f : u.A ⟶ a.A) (g : v.A ⟶ b.A) (r : v.A ⟶ u.A)
    [IsOpenImmersion l] [IsOpenImmersion r] (hc : g ≫ l = r ≫ f)
    (hr : f.base ⁻¹' Set.range l.base ⊆ Set.range r.base)
    [IsStronglyNoetherian b.B] (hf : (a.pull u f).IsFinite) :
    letI := (a.pull b l).toRingHom.toAlgebra
    letI := (a.pull u f).toRingHom.toAlgebra
    letI := (b.pull v g).toRingHom.toAlgebra
    letI := ((b.pull v g).toRingHom.comp (a.pull b l).toRingHom).toAlgebra
    ∃ (_ : IsScalarTower a.B b.B v.B) (m : u.B →ₐ[a.B] v.B),
      m.toRingHom = (u.pull v r).toRingHom ∧
      Function.Bijective (m.toLinearMap.liftBaseChange b.B) ∧
      (b.pull v g).IsFinite := by
  let := (a.pull b l).toRingHom.toAlgebra
  let := (a.pull u f).toRingHom.toAlgebra
  let := (b.pull v g).toRingHom.toAlgebra
  let := ((b.pull v g).toRingHom.comp (a.pull b l).toRingHom).toAlgebra
  have h₁ : (b.pull v g).comp (a.pull b l) = (u.pull v r).comp (a.pull u f) := by
    unfold pull
    rw [←presentationLimitHomPairHom_comp,←presentationLimitHomPairHom_comp,hc]
  have ht : IsScalarTower a.B b.B v.B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let m : u.B →ₐ[a.B] v.B := {
    (u.pull v r).toRingHom with
    commutes' := by
      have hh := congrArg Pair.Hom.toRingHom h₁
      rw [Pair.Hom.toRingHom_comp,Pair.Hom.toRingHom_comp] at hh
      exact fun x ↦ RingHom.congr_fun hh.symm x }
  have : Module.Finite a.B u.B := hf.finite
  obtain ⟨hi,hg⟩ := Push.base_change v.hS rfl rfl rfl m rfl hf
    (preimage_push a b u v l f g r hc hr)
  exact ⟨ht,m,rfl,hi,hg⟩

end AffineOpen

/-- A full affine preimage with a finite morphism of Huber pairs. -/
def FiniteOn {X Y : PreAdicSpace.{0}} (f : X ⟶ Y) (a : AffineOpen Y) : Prop :=
  ∃ (u : AffineOpen X) (g : u.A ⟶ a.A),
    Set.range u.j.base = f.base ⁻¹' Set.range a.j.base ∧
    g ≫ a.j = u.j ≫ f ∧ (a.pull u g).IsFinite

end ScottishTwentyFive.Eventual.Rigid
end
