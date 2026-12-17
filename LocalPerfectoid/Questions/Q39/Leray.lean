module

public import LocalPerfectoid.Questions.Q39.OrderedPullback
public import LocalPerfectoid.Questions.Q39.ExactStages
public import TauCeti.CategoryTheory.Limits.Lattice

/-! # Leray comparison under change of space and refinement

The refinement need not be the inverse-image cover and the inverse-image
cover need not be acyclic. We compare the two injective cokernel sequences
using exactness of sheaf pullback and injectivity on the target.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Inverse.Leray

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
  TauCeti.CategoryTheory
open TauCeti (injectiveCokernelSequence injectiveCokernelSequence_shortExact)

universe u
variable {X Y : TopCat.{u}} {α β : Type u} {U : α → Opens X} {V : β → Opens Y}
  (p : Y ⟶ X)
  (φ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ (fun i ↦ (Opens.map p).obj (U i)))
  {F : Ab X} {G : Ab Y}

abbrev acyclic (U : α → Opens X) (F : Ab X) : Prop :=
  ∀ s : Finset α, s.Nonempty → ∀ k, Subsingleton (F.H' (k + 1) (s.inf U))

def cech (a : F ⟶ (push p).obj G) :
    (cechComplexFunctor U).obj F.obj ⟶ (cechComplexFunctor V).obj G.obj :=
  p.cechComplexPullback U a.hom ≫ cechComplexMap G.obj φ

abbrev globalSections (a : F ⟶ (push p).obj G) : F.obj.obj (op ⊤) ⟶ G.obj.obj (op ⊤) :=
  a.hom.app (op ⊤)

theorem cech_aug (a : F ⟶ (push p).obj G) :
    cechAugmentation U isTerminalTop F.obj ≫ cech p φ a =
      (CochainComplex.single₀ AddCommGrpCat.{u}).map (globalSections p a) ≫
        cechAugmentation V isTerminalTop G.obj := by
  refine (p.cechAugmentation_comp_cechComplexPullback_assoc U
    (P := F.obj) (Q := G.obj) a.hom (cechComplexMap G.obj φ)).trans ?_
  exact ((CochainComplex.single₀ AddCommGrpCat.{u}).map (globalSections p a)) ≫=
    cechAugmentation_comp_cechComplexMap isTerminalTop G.obj φ

theorem cech_zero (hU : ⨆ i, U i = ⊤) (hV : ⨆ i, V i = ⊤)
    (a : F ⟶ (push p).obj G) :
    homologyMap (cech p φ a) 0 ≫ (TauCeti.Topology.homologyZeroCechIso V hV G).hom =
      (TauCeti.Topology.homologyZeroCechIso U hU F).hom ≫ AddCommGrpCat.ofHom (whole p a 0) := by
  have := TauCeti.Topology.quasiIsoAt_cechAugmentation_zero_of_iSup_eq_top U hU F
  rw [← cancel_epi (homologyMap (cechAugmentation U isTerminalTop F.obj) 0),
    ← homologyMap_comp_assoc, cech_aug, homologyMap_comp_assoc,
    TauCeti.Topology.homologyMap_cechAugmentation_comp_homologyZeroCechIso_hom,
    TauCeti.Topology.homologyMap_cechAugmentation_comp_homologyZeroCechIso_hom_assoc]
  erw [singleObjHomologySelfIso_hom_naturality_assoc]
  congr 1
  apply AddCommGrpCat.ext
  intro x
  apply (Sheaf.H.equiv₀ G isTerminalTop).injective
  change Sheaf.H.equiv₀ G isTerminalTop
    ((Sheaf.H.equiv₀ G isTerminalTop).symm (a.hom.app (op ⊤) x)) =
    Sheaf.H.equiv₀ G isTerminalTop (whole p a 0 ((Sheaf.H.equiv₀ F isTerminalTop).symm x))
  erw [AddEquiv.apply_symm_apply, whole_sections, AddEquiv.apply_symm_apply]

abbrev adjoint (a : (pb p).obj F ⟶ G) := ((adj p).homEquiv F G) a

theorem adjoint_comm {F' : Ab X} {G' : Ab Y} (a : (pb p).obj F ⟶ G)
    (a' : (pb p).obj F' ⟶ G') (f : F ⟶ F') (g : G ⟶ G')
    (h : a ≫ g = (pb p).map f ≫ a') :
    f ≫ adjoint p a' = adjoint p a ≫ (push p).map g := by
  unfold adjoint
  exact (Adjunction.homEquiv_naturality_left (adj p) f a').symm.trans
    ((congrArg ((adj p).homEquiv _ _) h.symm).trans
      (Adjunction.homEquiv_naturality_right (adj p) a g))

theorem cech_comm {F' : Ab X} {G' : Ab Y} (a : (pb p).obj F ⟶ G)
    (a' : (pb p).obj F' ⟶ G') (f : F ⟶ F') (g : G ⟶ G')
    (h : a ≫ g = (pb p).map f ≫ a') :
    cech p φ (adjoint p a) ≫ (cechComplexFunctor V).map g.hom =
      (cechComplexFunctor U).map f.hom ≫ cech p φ (adjoint p a') := by
  have hh := congrArg (fun t ↦ t.hom) (adjoint_comm p a a' f g h)
  have he := p.cechComplexPullback_naturality_assoc U (P := F.obj) (Q := G.obj)
    (P' := F'.obj) (Q' := G'.obj) (adjoint p a).hom (adjoint p a').hom f.hom g.hom hh
    (cechComplexMap G'.obj φ)
  refine Eq.trans ?_ he.symm
  exact (Category.assoc _ _ _).trans
    (_ ≫= (cechComplexMap_naturality G.obj g.hom φ).symm)

abbrev Q (F : Ab X) := cokernel (Injective.ι F)

theorem acyclic_Q (hF : acyclic U F) : acyclic U (Q F) :=
  fun s hs k ↦ Sheaf.H'.subsingleton_X₃ (injectiveCokernelSequence_shortExact F)
    _ (k + 1) (Abelian.Ext.subsingleton_of_injective _ _ _) (hF s hs (k + 1))

theorem exact (hF : acyclic U F) : (cechInjectiveCokernelSequence U F).ShortExact :=
  cechInjectiveCokernelSequence_shortExact U fun _ t ↦
    CompleteLattice.finite_product_of_forall_finset_inf
      (p := fun W ↦ Subsingleton (F.H' 1 W)) U (fun s hs ↦ hF s hs 0) t

theorem epi (hF : acyclic U F) (n : ℕ) : Epi ((exact hF).δ n (n + 1) rfl) :=
  (exact hF).epi_δ n (n + 1) _
    (exactAt_cechComplexFunctor_obj_obj_of_injective U (Injective.under F) n).isZero_homology

variable (w : (injectiveCokernelSequence F).map (pb p) ⟶ injectiveCokernelSequence G)

def comparison : cechInjectiveCokernelSequence U F ⟶ cechInjectiveCokernelSequence V G :=
  ShortComplex.homMk (cech p φ (adjoint p w.τ₁)) (cech p φ (adjoint p w.τ₂))
    (cech p φ (adjoint p w.τ₃))
    (cech_comm p φ _ _ (Injective.ι F) (Injective.ι G) w.comm₁₂)
    (cech_comm p φ _ _ (cokernel.π (Injective.ι F)) (cokernel.π (Injective.ι G)) w.comm₂₃)

theorem cech_delta (hF : acyclic U F) (hG : acyclic V G) (n : ℕ) :
    (exact hF).δ n (n + 1) rfl ≫ homologyMap (cech p φ (adjoint p w.τ₁)) (n + 1) =
      homologyMap (cech p φ (adjoint p w.τ₃)) n ≫ (exact hG).δ n (n + 1) rfl :=
  HomologySequence.δ_naturality (comparison p φ w) _ _ n (n + 1) rfl

theorem whole_delta (n : ℕ) :
    AddCommGrpCat.ofHom (whole p (adjoint p w.τ₃) n) ≫
        AddCommGrpCat.ofHom (Sheaf.H.δ (injectiveCokernelSequence_shortExact G) n (n + 1) rfl) =
      AddCommGrpCat.ofHom (Sheaf.H.δ (injectiveCokernelSequence_shortExact F) n (n + 1) rfl) ≫
        AddCommGrpCat.ofHom (whole p (adjoint p w.τ₁) (n + 1)) := by
  have e (F : Ab X) (G : Ab Y) (f : (pb p).obj F ⟶ G) :
      mate p (adjoint p f) = f := ((adj p).homEquiv _ _).symm_apply_apply f
  unfold whole
  erw [e, e]
  apply AddCommGrpCat.ext
  intro z
  exact (Sheaf.H.map_pullback_δ (pb p) (constantMap p)
    (injectiveCokernelSequence_shortExact F) (injectiveCokernelSequence_shortExact G)
      w n (n + 1) rfl z).symm

/-- Comparison of pullback along a continuous map followed by an arbitrary
refinement with pullback on global sheaf cohomology. Only the two end
covers must be acyclic. -/
theorem natural (hU : ⨆ i, U i = ⊤) (hV : ⨆ i, V i = ⊤) (n : ℕ)
    {F : Ab X} {G : Ab Y} (hF : acyclic U F) (hG : acyclic V G)
    (a : F ⟶ (push p).obj G) :
    homologyMap (cech p φ a) n ≫ (TauCeti.Topology.homologyCechComplexIsoH V hV G hG n).hom =
      (TauCeti.Topology.homologyCechComplexIsoH U hU F hF n).hom ≫
        AddCommGrpCat.ofHom (whole p a n) := by
  induction n generalizing F G with
  | zero =>
    rw [TauCeti.Topology.homologyCechComplexIsoH_zero,
    TauCeti.Topology.homologyCechComplexIsoH_zero]
    exact cech_zero p φ hU hV a
  | succ n ih =>
    let w : (injectiveCokernelSequence F).map (pb p) ⟶ injectiveCokernelSequence G :=
      ((injectiveCokernelSequence_shortExact F).map_of_exact (pb p)).homOfInjective (mate p a)
    have ew : adjoint p w.τ₁ = a := by
      unfold w
      rw [ShortComplex.ShortExact.homOfInjective_τ₁]
      exact ((adj p).homEquiv _ _).apply_symm_apply a
    have hδC := cech_delta p φ w hF hG n
    have hδH := whole_delta p w n
    rw [ew] at hδC hδH
    have := epi hF n
    have hi := ih (acyclic_Q hF) (acyclic_Q hG) (adjoint p w.τ₃)
    have hUδ := TauCeti.Topology.δ_comp_homologyCechComplexIsoH_succ_hom
      U hU F hF (acyclic_Q hF) (exact hF) n
    have hVδ := TauCeti.Topology.δ_comp_homologyCechComplexIsoH_succ_hom
      V hV G hG (acyclic_Q hG) (exact hG) n
    rw [← cancel_epi ((exact hF).δ n (n + 1) rfl), reassoc_of% hδC, hVδ,
      reassoc_of% hi, hδH, ← reassoc_of% hUδ]

end ScottishThirtyNine.Inverse.Leray

namespace ScottishThirtyNine.Charts.Ordered.SectionsIso

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Inverse

variable {X Y : TopCat.{0}} {R α β : Type} [CommRing R] {f : α → R} {h : β → R}
  {U : α → Opens X} {W : α × β → Opens Y} {F : Ab X} {G : Ab Y}
  [Finite α] [Finite β] [LinearOrder α] [LinearOrder (α × β)]

/-- The chart-to-sheaf comparison respects product refinements, even on
different spaces, provided the individual fraction maps agree on sections. -/
theorem sheafEquiv_restrict (E : SectionsIso f U F) (E' : SectionsIso (combine f h) W G)
    (hU : ⨆ i, U i = ⊤) (hW : ⨆ i, W i = ⊤)
    (hF : Leray.acyclic U F) (hG : Leray.acyclic W G)
    (p : Y ⟶ X) (a : F ⟶ (push p).obj G) (hp : ∀ i, W i ≤ (Opens.map p).obj (U i.1))
    (n : ℕ)
    (hc : ∀ (t : Fin (n + 2) → α × β) (x : chart f (Prod.fst ∘ t))
      (y : chart (combine f h) t), y.val = project f h t x.val →
      tupleMap p a.hom hp t (E.component (Prod.fst ∘ t) x) = E'.component t y)
    (z : H f (n + 1)) :
    E'.sheafEquiv hW hG n (restrictClasses f h (n + 1) z) =
      whole p a (n + 1) (E.sheafEquiv hU hF n z) := by
  let T := TauCeti.Topology.homologyCechComplexIsoH W hW G hG (n + 1)
  refine (congrArg T.hom (E.change_classes E' p a.hom hp n hc z).symm).trans ?_
  exact ConcreteCategory.congr_hom
    (Leray.natural p (projectionCover p hp) hU hW (n + 1) hF hG a) (E.cechEquiv n z)

end ScottishThirtyNine.Charts.Ordered.SectionsIso
end
