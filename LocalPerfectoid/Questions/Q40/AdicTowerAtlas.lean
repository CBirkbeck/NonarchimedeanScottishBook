module
public import LocalPerfectoid.Shared.AdicFibreAtlas
public import LocalPerfectoid.Shared.AdicTowerDensity

/-!
# Arbitrary affinoid opens of a perfectoid space in characteristic p

A chart used to check tilde-limit density need not be a member of a given
perfectoid atlas. We pull the atlas to the chart, use perfect sections on
arbitrary opens of each perfectoid model, and glue on the chart.
-/

@[expose] public section

namespace LocalPerfectoid.ScottishBook.Tower
noncomputable section
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
  TauCeti.AdicSpace LocalPerfectoid.Fibres CategoryTheory TopologicalSpace Opposite

set_option maxHeartbeats 1500000

abbrev affine {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    (Q : PairOfDefinition R) (S : Pair R) (hQ : Q.ringOfDefinition ≤ S.plus) :=
  chart Q S.plus S.isRingOfIntegralElements.isPowerBounded_of_mem hQ

theorem restrict_open_perfect (p : ℕ) {X Z : PreAdicSpace.{0}}
    (W : Opens Z) (e : X ≅ Z.restrict W.isOpenEmbedding)
    (U : Opens Z) (hU : PerfectSections p (Z.restrict U.isOpenEmbedding))
    (V : Opens X) (hv : V ≤
      (Opens.map (e.hom ≫ Z.ofRestrict W.isOpenEmbedding).base).obj U) :
    PerfectRing (X.toPresheafedSpace.presheaf.obj (op V)).obj p := by
  let f := (PreAdicSpace.forgetToPresheafedSpace.mapIso e).inv
  let a := asIso (f.c.app (op V))
  let L := (Opens.map e.inv.base).obj V
  have hs : W.isOpenEmbedding.functor.obj L ≤ U := by
    rintro _ ⟨x,hx,rfl⟩
    have ht := hv (show e.inv.base x ∈ V from hx)
    rw [PreAdicSpace.comp_base,PreAdicSpace.ofRestrict_base] at ht
    change W.inclusion' (e.hom.base (e.inv.base x)) ∈ U at ht
    let k := TopCat.homeoOfIso (PreAdicSpace.forgetToTop.mapIso e)
    change W.inclusion' (k (k.symm x)) ∈ U at ht
    exact (congrArg (fun y => W.inclusion' y ∈ U) (k.apply_symm_apply x)).mp ht
  have ht := perfect_sections_of_restrict U hU _ hs
  refine @MulEquiv.perfectRing _ _ _ _ (RingEquiv.ofRingHom a.inv.hom.val a.hom.hom.val
    (RingHom.ext a.hom_inv_id_apply) (RingHom.ext a.inv_hom_id_apply)).toMulEquiv p ?_
  exact ht

theorem perfect_for_chart {A : Type} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
    {Z : PreAdicSpace.{0}} (j : A →+* sections Z) (h : PerfectoidAtlas Z)
    {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [IsTateRing R] [CompleteSpace R] [T2Space R] (S : Pair R)
    (Q : PairOfDefinition R) (hQ : Q.ringOfDefinition ≤ S.plus)
    (hs : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa S.plus))
      (presentationLimitPresheaf Q S.plus))
    (W : Opens Z) (e : affine Q S hQ ≅ Z.restrict W.isOpenEmbedding) :
    PerfectRing R p := by
  let X := affine Q S hQ
  let i := e.hom ≫ Z.ofRestrict W.isOpenEmbedding
  choose U hU hmodels using h
  let V (z : Z) : Opens X := (Opens.map i.base).obj (U z)
  have hr (z : Z) (L : Opens X) (hv : L ≤ V z) :
      PerfectRing (presentationLimit (P := Q) S.plus L) p := by
    have h₀ := perfect_sections_of_model (p := p) _
      ((Z.ofRestrict (U z).isOpenEmbedding).appTop.comp j) (hmodels z)
    have h₁ := restrict_open_perfect p W e _ h₀ L hv
    change PerfectRing ((presentationLimitPresheaf Q S.plus).obj (op L)).obj p at h₁
    rw [presentationLimitPresheaf_obj] at h₁
    exact h₁
  have hg := perfect_glue Q p hs ⊤ V (fun _ => le_top)
    (fun x _ => ⟨i.base x,hU (i.base x)⟩) (fun x => hr x _ le_rfl) (fun x y => hr x _ inf_le_left)
  refine @MulEquiv.perfectRing _ _ _ _ (sectionsEquiv S Q hQ).toMulEquiv p ?_
  change PerfectRing ((presentationLimitPresheaf Q S.plus).obj (op ⊤)).obj p
  rw [presentationLimitPresheaf_obj]
  exact hg

end
end LocalPerfectoid.ScottishBook.Tower
