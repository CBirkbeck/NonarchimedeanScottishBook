module
public import LocalPerfectoid.Questions.Q25.ChartRational
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.OpenImmersion
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Comap
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! # Comparison on a possibly non-surjective open chart -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Model

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function

open Topology TopologicalSpace UniformSpace CategoryTheory Filter
open ScottishTwentyOne.Tilde ScottishTwentyFive.Eventual.Local

variable {B C : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsTateRing B]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [CompleteSpace C] [T2Space C] [IsTateRing C]
    (R : Pair C) (S : Pair B)
    (hs : IsSheafyForEveryPresentation S.plus)
    (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (θ : C →+* B) (hθ : Continuous θ) (hθp : ∀ a ∈ R.plus, θ a ∈ S.plus)

local notation "F" => spaComapTopHom θ hθ hθp
local notation "V⁻" => Functor.obj (Opens.map F)

open Opposite

private theorem iso_on_image {X Y : TopCat.{0}} {D : Type 1} [Category.{0} D]
    (g : X ⟶ Y) (hg : IsOpenEmbedding g) (L : Y.Presheaf D) (M : X.Presheaf D)
    (hL : L.IsSheaf) (hM : M.IsSheaf)
    (α : L ⟶ (TopCat.Presheaf.pushforward D g).obj M)
    (U : Set (Opens Y)) (hU : Opens.IsBasis U)
    (h : ∀ V ∈ U, (∀ x ∈ V, ∃ y, g y = x) → IsIso (α.app (op V)))
    (W : Opens X) : IsIso (α.app (op (hg.functor.obj W))) := by
  let L' : X.Sheaf D := ⟨_, TopCat.Presheaf.isSheaf_of_isOpenEmbedding hg hL⟩
  let M' : X.Sheaf D := ⟨_, TopCat.Presheaf.isSheaf_of_isOpenEmbedding hg
    (TopCat.Sheaf.pushforward_sheaf_of_sheaf g hM)⟩
  let β : L' ⟶ M' := ⟨Functor.whiskerLeft hg.functor.op α⟩
  let I := {V : Opens X // hg.functor.obj V ∈ U}
  have hB : Opens.IsBasis (Set.range (fun i : I ↦ i.val)) := by
    rw [Opens.isBasis_iff_nbhd]
    intro V x hx
    obtain ⟨Z, hZ, hxZ, hZV⟩ := Opens.isBasis_iff_nbhd.mp hU
      (show g x ∈ hg.functor.obj V from ⟨x, hx, rfl⟩)
    let T := (Opens.map g).obj Z
    have ht : hg.functor.obj T = Z := by
      apply le_antisymm
      · rintro _ ⟨y, hy, rfl⟩
        exact hy
      · intro z hz
        obtain ⟨y, _, rfl⟩ := hZV hz
        exact ⟨y, hz, rfl⟩
    refine ⟨T, ⟨⟨T, ht.symm ▸ hZ⟩, rfl⟩, hxZ, ?_⟩
    intro y hy
    obtain ⟨t, ht, he⟩ := hZV hy
    exact hg.injective he ▸ ht
  have : IsIso β := TopCat.Sheaf.isIso_iff_isIso_basis hB fun i ↦
    h _ i.property (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩)
  have hβ := (TopCat.Sheaf.forget D X).map_isIso β
  have : IsIso β.hom := hβ
  exact inferInstanceAs (IsIso (β.hom.app (op W)))

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [IsTateRing A]
variable (P : ℕ → PairOfDefinition A) (v : ℕ → A →+* B) (hc : ∀ n, Continuous (v n))
    (hp : ∀ n a, a ∈ powerBoundedSubring A → v n a ∈ S.plus)

/-- The actual morphism of pre-adic spaces is an open immersion whenever
the chart is open on points and has local finite-stage approximation. -/
theorem chart_open_immersion [IsStablyUniform C] (hr : IsSheafyForEveryPresentation R.plus)
    (u : ℕ → A →+* C) (huc : ∀ n, Continuous (u n))
    (hup : ∀ n a, a ∈ powerBoundedSubring A → u n a ∈ R.plus)
    (he : ∀ n, θ.comp (u n) = v n) (hi : IsOpenEmbedding F)
    (hl : LocallyApproximable S hs Q hQ P v hc hp) :
    PreAdicSpace.IsOpenImmersion
      (presentationLimitPreAdicSpaceComap θ hθ hθp
        R.isRingOfIntegralElements.isPowerBounded_of_mem
        S.isRingOfIntegralElements.isPowerBounded_of_mem
        hW hQ (hs.isSheaf Q hQ)) := by
  unfold PreAdicSpace.IsOpenImmersion
  rw [presentationLimitPreAdicSpaceComap_toHom]
  refine ⟨hi, fun U ↦ ?_⟩
  have hB : Opens.IsBasis (spaRationalOpens R.plus) := by
    rw [Opens.isBasis_iff_nbhd]
    intro V x hx
    obtain ⟨q, hq, hx', hV⟩ := exists_presentation_mem_spaBasicOpen_le W hx
    exact ⟨_, spaBasicOpen_mem_spaRationalOpens hq, hx', hV⟩
  apply iso_on_image F hi (presentationLimitPresheaf W R.plus) (presentationLimitPresheaf Q S.plus)
    (hr.isSheaf W hW) (hs.isSheaf Q hQ) (presentationLimitPresheafComap θ hθ hθp
      S.isRingOfIntegralElements.isPowerBounded_of_mem (hs.isSheaf Q hQ))
    _ hB _ U
  intro V hV hs'
  rw [presentationLimitPresheafComap_app]
  let m := presentationLimitComap (P := W) (P' := Q) θ hθ hθp
    S.isRingOfIntegralElements.isPowerBounded_of_mem (hs.isSheaf Q hQ) V
  obtain ⟨hcl, ho⟩ := chart_rational R S hs W hW Q hQ θ hθ hθp P v hc hp hr
    u huc hup he hi.isInducing hl hV hs'
  have hm : IsIso m := by
    apply (ObjectProperty.isIso_hom_iff m).mp
    have : IsIso ((forget₂ _root_.TopCommRingCat TopCat).map m.hom) :=
      (TopCat.isIso_iff_isHomeomorph _).mpr (isHomeomorph_iff_isEmbedding_surjective.mpr
        ⟨hcl.isEmbedding, ho⟩)
    exact isIso_of_reflects_iso m.hom (forget₂ _root_.TopCommRingCat TopCat)
  dsimp only [m] at hm
  infer_instance

end ScottishTwentyFive.Eventual.Model
end
