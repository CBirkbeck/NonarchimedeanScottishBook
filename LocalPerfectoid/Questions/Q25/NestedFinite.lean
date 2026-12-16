module
public import LocalPerfectoid.Questions.Q25.StrongFinite

/-! # Finiteness descends along arbitrary strongly noetherian affinoid inclusions -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace

set_option maxHeartbeats 1700000

/-- Restriction to a smaller strongly noetherian affinoid is finite.
The larger base chart need not be strongly noetherian. There is no hypothesis
on the inverse image of the smaller affinoid or the morphism outside the
larger one. -/
theorem FiniteOn.restrict {X Y : AdicSpace.{0}} {f : X ⟶ Y}
    {a b : AffineOpen Y.obj} [IsStronglyNoetherian a.B]
    (h : FiniteOn f.hom b) (hle : a.U ≤ b.U) : FiniteOn f.hom a := by
  cases isEmpty_or_nonempty (spa a.S.plus) with
  | inl _ => exact FiniteOn.empty_target f a
  | inr _ =>
    refine FiniteOn.of_basis f.hom a (Binary.finite_laurent f.hom X.property.isSheafy) ?_
    intro y hy
    obtain ⟨z,rfl⟩ := hle hy
    obtain ⟨p,hp,hz,hp'⟩ := exists_presentation_mem_spaBasicOpen_le b.Q
      (show z ∈ (Opens.map b.j.base).obj a.U from hy)
    obtain ⟨d,hd,hf⟩ := h.rational p.num p.den hp
    refine ⟨d,?_,?_,hf⟩
    · change b.j.base z ∈ Set.range d.j.base
      rw [hd]
      exact Set.mem_image_of_mem b.j.base hz
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := hd ▸ show x ∈ Set.range d.j.base from hx
      exact hp' hu

end ScottishTwentyFive.Eventual.Rigid
end
