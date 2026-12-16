module
public import LocalPerfectoid.Questions.Q25.CoverBasis
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.GlobalSections

/-! # Uniqueness over dense affinoid charts of a tilde-limit -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace Opposite
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

set_option maxHeartbeats 1400000

variable {X Y Z : PreAdicSpace.{0}}

theorem appTop_induced (f : Z ⟶ Y) (l : Y ⟶ X) (V : Opens X)
    (hV : ⊤ ≤ (Opens.map l.base).obj V) (h' : ⊤ ≤ (Opens.map (f ≫ l).base).obj V)
    (s : X.toRingPresheafedSpace.presheaf.obj (op V)) :
    f.appTop (induced l V hV s) = induced (f ≫ l) V h' s := by
  have he : (l.c.app (op V) ≫ Y.toPresheafedSpace.presheaf.map (homOfLE hV).op) ≫
      f.c.app (op ⊤) = (f ≫ l).c.app (op V) ≫ Z.toPresheafedSpace.presheaf.map
        (homOfLE h').op := by
    erw [Category.assoc,f.c.naturality (homOfLE hV).op,←Category.assoc]
  rw [PreAdicSpace.Hom.appTop_def]
  exact congrArg (fun u ↦ u.hom.val s) he

theorem appTop_imageSections {f g : Z ⟶ Y} {l : Y ⟶ X} (h : f ≫ l = g ≫ l)
    {s : SpaceSections Y} (hs : s ∈ imageSections l) : f.appTop s = g.appTop s := by
  obtain ⟨V,hV,a,rfl⟩ := hs
  have he {u v : Z ⟶ X} (e : u = v) (hu : ⊤ ≤ (Opens.map u.base).obj V)
      (hv : ⊤ ≤ (Opens.map v.base).obj V) :
      induced u V hu a = induced v V hv a := by subst v; rfl
  have hf : ⊤ ≤ (Opens.map (f ≫ l).base).obj V := fun z _ ↦ hV (show f.base z ∈ ⊤ from trivial)
  have hg : ⊤ ≤ (Opens.map (g ≫ l).base).obj V := fun z _ ↦ hV (show g.base z ∈ ⊤ from trivial)
  exact (appTop_induced f l V hV hf a).trans
    ((he h hf hg).trans (appTop_induced g l V hV hg a).symm)

/-- At a dense chart, the whole global-sections pullback is forced by the legs. -/
theorem dense_appTop {ι : Type*} (l : ι → (Y ⟶ X))
    (hd : Dense (⋃ i, imageSections (l i))) {f g : Z ⟶ Y}
    (h : ∀ i, f ≫ l i = g ≫ l i) : f.appTop = g.appTop := by
  apply RingHom.ext
  intro s
  refine closure_minimal ?_ (isClosed_eq f.continuous_appTop g.continuous_appTop) (hd s)
  intro t ht
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ht
  exact appTop_imageSections (h i) hi

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B) (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)

/-- Uniqueness of a lift from any sheafy source, even for arbitrary families
of morphisms with dense induced sections. -/
theorem dense_unique (hZ : isSheafy Z) {ι : Type*} (l : ι → (aff S Q hQ ⟶ X))
    (hd : Dense (⋃ i, imageSections (l i))) {f g : Z ⟶ aff S Q hQ}
    (h : ∀ i, f ≫ l i = g ≫ l i) : f = g := by
  apply presentationLimitAppTop_injective Q _ S.isRingOfIntegralElements.isPowerBounded_of_mem hQ hZ
  rw [presentationLimitAppTop_eq_appTop_comp,presentationLimitAppTop_eq_appTop_comp,
    dense_appTop l hd h]

/-- A common affinoid open suffices to test equality of maps by the section
pullbacks on opens containing both images. -/
theorem common_unique (hZ : isSheafy Z) (w : aff S Q hQ ⟶ X) [IsOpenImmersion w]
    {f g : Z ⟶ X} (hf : Set.range f.base ⊆ Set.range w.base)
    (hg : Set.range g.base ⊆ Set.range w.base)
    (h : ∀ (V : Opens X), Set.range w.base ⊆ (V : Set X) → ∀ (hV : ⊤ ≤ (Opens.map f.base).obj V)
      (hV' : ⊤ ≤ (Opens.map g.base).obj V), induced f V hV = induced g V hV') : f = g := by
  let a := IsOpenImmersion.lift w f hf
  let b := IsOpenImmersion.lift w g hg
  have ha : a ≫ w = f := IsOpenImmersion.lift_fac _ _ _
  have hb : b ≫ w = g := IsOpenImmersion.lift_fac _ _ _
  have he : a.appTop = b.appTop := by
    apply RingHom.ext
    intro s
    have hs : s ∈ imageSections w := by
      simpa only [Category.id_comp,PreAdicSpace.Hom.appTop_id,RingHom.id_apply] using
        imageSections_of_open (𝟙 _) w s
    obtain ⟨V,hV,u,rfl⟩ := hs
    have hVa : ⊤ ≤ (Opens.map (a ≫ w).base).obj V := fun z _ ↦ hV (show a.base z ∈ ⊤ from trivial)
    have hVb : ⊤ ≤ (Opens.map (b ≫ w).base).obj V := fun z _ ↦ hV (show b.base z ∈ ⊤ from trivial)
    refine (appTop_induced a w V hV hVa u).trans (Eq.trans ?_
      (appTop_induced b w V hV hVb u).symm)
    have heq : ∀ h₁ h₂, induced (a ≫ w) V h₁ = induced (b ≫ w) V h₂ := by
      rw [ha,hb]
      exact h V (by rintro _ ⟨x,rfl⟩; exact hV (show x ∈ ⊤ from trivial))
    exact DFunLike.congr_fun (heq hVa hVb) u
  have hab : a = b := by
    apply presentationLimitAppTop_injective Q _ S.isRingOfIntegralElements.isPowerBounded_of_mem hQ hZ
    rw [presentationLimitAppTop_eq_appTop_comp,presentationLimitAppTop_eq_appTop_comp,he]
  rw [←ha,←hb,hab]

variable {C : Type} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C]
    (R : Pair C) (hR : IsSheafyForEveryPresentation R.plus)
    (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)

include hR in
omit [IsUniformAddGroup C] [CompleteSpace C] [T2Space C] in
theorem sheafy_aff : isSheafy (aff R W hW) :=
  (isSheafy_presentationLimitPreAdicSpace_iff W R.plus _ hW).mpr (hR.isSheaf W hW)

include hR in
omit [IsUniformAddGroup C] [CompleteSpace C] [T2Space C] in
theorem dense_unique_restrict (U : Opens (aff R W hW)) {ι : Type*}
    (l : ι → (aff S Q hQ ⟶ X)) (hd : Dense (⋃ i, imageSections (l i)))
    {f g : (aff R W hW).restrict U.isOpenEmbedding ⟶ aff S Q hQ}
    (h : ∀ i, f ≫ l i = g ≫ l i) : f = g :=
  dense_unique S Q hQ (isSheafy_of_isOpenImmersion (sheafy_aff R hR W hW)
    ((aff R W hW).ofRestrict U.isOpenEmbedding)) l hd h

include hR in
omit [IsUniformAddGroup C] [CompleteSpace C] [T2Space C] in
theorem common_unique_aff (w : aff S Q hQ ⟶ X) [IsOpenImmersion w]
    {f g : aff R W hW ⟶ X} (hf : Set.range f.base ⊆ Set.range w.base)
    (hg : Set.range g.base ⊆ Set.range w.base)
    (h : ∀ (V : Opens X), Set.range w.base ⊆ (V : Set X) → ∀ (hV : ⊤ ≤ (Opens.map f.base).obj V)
      (hV' : ⊤ ≤ (Opens.map g.base).obj V), induced f V hV = induced g V hV') : f = g :=
  common_unique S Q hQ (sheafy_aff R hR W hW) w hf hg h

end ScottishTwentyFive.Eventual.Rigid
end
