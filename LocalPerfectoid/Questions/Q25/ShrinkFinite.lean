module
public import LocalPerfectoid.Questions.Q25.AffineComparison

/-! # Transferring finiteness to nested affinoid charts -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace

set_option maxHeartbeats 2200000

/-- Finiteness passes to any nested affine chart which is strongly
noetherian and whose full inverse image is affinoid. -/
theorem FiniteOn.shrink {X Y : PreAdicSpace.{0}} {f : X ⟶ Y} {b a : AffineOpen Y}
    [IsStronglyNoetherian a.B] (h : FiniteOn f b) (hle : a.U ≤ b.U)
    (u : AffineOpen X) (hu : Set.range u.j.base = f.base ⁻¹' Set.range a.j.base) :
    FiniteOn f a := by
  obtain ⟨v,g,hv,hg,hfin⟩ := h
  let l := IsOpenImmersion.lift b.j a.j hle
  have hl : l ≫ b.j = a.j := IsOpenImmersion.lift_fac _ _ _
  have hi : Set.range u.j.base ⊆ Set.range v.j.base := by
    rw [hu,hv]
    exact Set.preimage_mono hle
  let r := IsOpenImmersion.lift v.j u.j hi
  have hr : r ≫ v.j = u.j := IsOpenImmersion.lift_fac _ _ _
  have ha : Set.range (u.j ≫ f).base ⊆ Set.range a.j.base := by
    rintro _ ⟨x,rfl⟩
    exact show u.j.base x ∈ f.base ⁻¹' Set.range a.j.base by rw [←hu]; exact Set.mem_range_self x
  let k := IsOpenImmersion.lift a.j (u.j ≫ f) ha
  have hk : k ≫ a.j = u.j ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hc : k ≫ l = r ≫ g := by
    rw [←cancel_mono b.j,Category.assoc,hl,hk,Category.assoc,hg,←Category.assoc,hr]
  have hpre : g.base ⁻¹' Set.range l.base ⊆ Set.range r.base := by
    rintro x ⟨y,hy⟩
    have hh : v.j.base x ∈ Set.range u.j.base := by
      rw [hu]
      refine ⟨y,?_⟩
      exact (congrArg (fun a ↦ a.base y) hl.symm).trans
        ((congrArg b.j.base hy).trans (congrArg (fun a ↦ a.base x) hg))
    obtain ⟨z,hz⟩ := hh
    exact ⟨z,v.j.isOpenEmbedding.injective
      ((congrArg (fun a ↦ a.base z) hr).trans hz)⟩
  have : IsOpenImmersion l := IsOpenImmersion.isOpenImmersion_lift _ _ _
  have : IsOpenImmersion r := IsOpenImmersion.isOpenImmersion_lift _ _ _
  obtain ⟨_,_,_,_,hf'⟩ := AffineOpen.preimage_finite b a v u l g k r hc hpre hfin
  exact ⟨u,k,hu,hk,hf'⟩

end ScottishTwentyFive.Eventual.Rigid
end
