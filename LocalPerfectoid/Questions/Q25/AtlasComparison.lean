module
public import LocalPerfectoid.Questions.Q25.ChartComparison

/-! # Comparing a prescribed adic model with a dense affinoid model -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Model

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function
open Topology TopologicalSpace UniformSpace CategoryTheory
open ScottishTwentyOne.Tilde ScottishTwentyFive.Eventual.Local
open PreAdicSpace

abbrev SpaceSections (X : PreAdicSpace.{0}) :=
  (X.toPresheafedSpace.presheaf.obj (Opposite.op ⊤)).obj

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [IsTateRing A]
    (f : A →+* A) (X : PreAdicSpace.{0}) (e : X ≃ₜ Isometric.compatible f)
    (a : ℕ → A →+* SpaceSections X)

/-- A uniform, sheafy affinoid neighbourhood of each point of the prescribed
model, with the induced stage maps and local approximability. Neither affinoidness
of the model nor global density on it are included. -/
def UniformAtlas : Prop :=
  ∀ x : X, ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
    (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B) (_ : T2Space B)
    (_ : IsUniform B) (S : Pair B) (hs : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (w : presentationLimitPreAdicSpace Q S.plus
      S.isRingOfIntegralElements.isPowerBounded_of_mem hQ ⟶ X)
    (P : ℕ → PairOfDefinition A) (v : ℕ → A →+* B) (hc : ∀ n, Continuous (v n))
    (hp : ∀ n a, a ∈ powerBoundedSubring A → v n a ∈ S.plus),
      IsOpenImmersion w ∧ x ∈ Set.range w.base ∧ (∀ n z, v (n + 1) (f z) = v n z) ∧
      (∀ y i, ((e (w.base y)).val i).val = ValuationSpectrum.comap (v i) y.val) ∧
      (∀ i z, w.appTop (a i z) = (presentationLimitPreAdicSpaceTopIso Q S.plus
        S.isRingOfIntegralElements.isPowerBounded_of_mem hQ).inv.val (v i z)) ∧
      LocallyApproximable S hs Q hQ P v hc hp

variable {C : Type} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [CompleteSpace C] [T2Space C] [IsTateRing C]
    (R : Pair C) (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)

local notation "Y" => presentationLimitPreAdicSpace W R.plus
    R.isRingOfIntegralElements.isPowerBounded_of_mem hW
local notation "YΓ" => presentationLimitAppTop W R.plus
    R.isRingOfIntegralElements.isPowerBounded_of_mem hW

private lemma charts_ext {I : Type} {V : I → PreAdicSpace.{0}} (w : ∀ i, V i ⟶ X)
    [∀ i, IsOpenImmersion (w i)] (hX : isSheafy X)
    (hw : ∀ x : X, ∃ i, x ∈ Set.range (w i).base)
    (s t : SpaceSections X) (h : ∀ i, (w i).appTop s = (w i).appTop t) : s = t := by
  let U : I → Opens X := fun i ↦
    ⟨Set.range (w i).base, (w i).isOpenEmbedding.isOpenMap.isOpen_range⟩
  have hU : ⨆ i, U i = ⊤ := eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr (hw x)
  apply ext_of_appTop_ofRestrict hX U hU
  intro i
  rw [← IsOpenImmersion.isoRestrictOfRangeEq_inv_comp (w i) (O := U i) rfl,
    PreAdicSpace.Hom.appTop_comp, RingHom.comp_apply, RingHom.comp_apply, h]

/-- The given model itself is isomorphic to the dense stably uniform
affinoid, respecting every path and all prescribed stage pullbacks. -/
theorem comparison_of_atlas [IsStablyUniform C] (hr : IsSheafyForEveryPresentation R.plus)
    (u : ℕ → A →+* C) (huc : ∀ n, Continuous (u n))
    (hup : ∀ n a, a ∈ powerBoundedSubring A → u n a ∈ R.plus)
    (hu : ∀ n a, u (n + 1) (f a) = u n a) (hd : Dense (⋃ i, Set.range (u i)))
    (E : spa R.plus ≃ₜ Isometric.compatible f)
    (hE : ∀ x i, ((E x).val i).val = ValuationSpectrum.comap (u i) x.val)
    (hX : isSheafy X) (hl : UniformAtlas f X e a) :
    ∃ φ : X ≅ Y, (∀ x, E (φ.hom.base x) = e x) ∧ ∀ i z, YΓ φ.hom (u i z) = a i z := by
  have hlocal (x : X) : ∃ (V : PreAdicSpace.{0}) (w : V ⟶ X) (g : V ⟶ Y),
      IsOpenImmersion w ∧ x ∈ Set.range w.base ∧ IsOpenImmersion g ∧
      (∀ y, E (g.base y) = e (w.base y)) ∧ ∀ i z, YΓ g (u i z) = w.appTop (a i z) := by
    obtain ⟨B, _, _, _, _, _, _, _, _, S, hs, Q, hQ, w, P, v, hc, hp, hw, hx, hv, he, ha, hl'⟩ :=
      hl x
    have ho : IsOpenEmbedding (fun y : spa S.plus ↦ e (w.base y)) :=
      e.isOpenEmbedding.comp w.isOpenEmbedding
    obtain ⟨g, hg, he', ha'⟩ := chart_comparison R S hs W hW Q hQ P v hc hp f hv _
      ho he hr u huc hup hu hd E hE hl'
    exact ⟨_, w, g, hw, hx, hg, he', fun i z ↦ (ha' i z).trans (ha i z).symm⟩
  choose V w g hw hx hg he ha using hlocal
  have hw' (x : X) : ∃ i, x ∈ Set.range (w i).base := ⟨x, hx x⟩
  have he' (i : X) (x : V i) : (e.trans E.symm) ((w i).base x) = (g i).base x :=
    E.symm_apply_eq.mpr (he i x).symm
  have hY : isSheafy Y := (isSheafy_presentationLimitPreAdicSpace_iff W R.plus _ hW).mpr
    (hr.isSheaf W hW)
  have hd' : DenseRange (fun t : ℕ × A ↦ u t.1 t.2) := by
    apply hd.mono
    intro x hx
    obtain ⟨i, z, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨(i, z), rfl⟩
  obtain ⟨φ, hφ, hbase⟩ := atlas_iso w g hX hY hw' (e.trans E.symm) he' (by
    intro i j Z hZ k l heq
    apply presentationLimitPreAdicSpace_hom_ext_of_denseRange W R.plus
      R.isRingOfIntegralElements.isPowerBounded_of_mem hW hd' hZ
    rintro ⟨n, b⟩
    rw [presentationLimitAppTop_comp, presentationLimitAppTop_comp, RingHom.comp_apply,
      RingHom.comp_apply, ha, ha]
    change (k.appTop.comp (w i).appTop) (a n b) = (l.appTop.comp (w j).appTop) (a n b)
    rw [← PreAdicSpace.Hom.appTop_comp, ← PreAdicSpace.Hom.appTop_comp, heq])
  refine ⟨φ, fun x ↦ (congrArg E (hbase x)).trans (E.apply_symm_apply _), fun i z ↦ ?_⟩
  apply charts_ext X w hX hw'
  intro j
  rw [← RingHom.comp_apply, ← presentationLimitAppTop_comp, hφ, ha]

end ScottishTwentyFive.Eventual.Model
end
