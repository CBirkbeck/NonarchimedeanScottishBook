module

public import LocalPerfectoid.Questions.Q16.Saturation
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-! # The pro-étale categorical criterion and comparison of both sites

This proof uses left exactness of sheafification. There is no assumption
of subcanonicity.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Etale

open TauCeti CategoryTheory Limits Site Set Opposite

variable {p : ℕ} [Fact p.Prime] {A B X : Aff p} {Y : Sheaf (proTopology p) (Type 1)}

abbrev chartMap (v : pRep p A ⟶ Y) : rep A ⟶ Y.obj :=
  (sheafificationAdjunction (proTopology p) (Type 1)).homEquiv (rep A) Y v

theorem chartMap_app (v : pRep p A ⟶ Y) (a : X ⟶ A) :
    (chartMap v).app (op X) ⟨a⟩ = value (pMap p a ≫ v) := by
  rw [value_comp]
  have e := (uliftYonedaEquiv_naturality (chartMap v) a.op).symm
  change (chartMap v).app (op X) ⟨𝟙 _ ≫ a⟩ = _ at e
  rwa [Category.id_comp] at e

theorem chartMap_desc (v : pRep p A ⟶ Y) :
    (sheaf (proTopology p)).map (chartMap v) ≫
      (sheafificationAdjunction (proTopology p) (Type 1)).counit.app Y = v := by
  let adj := sheafificationAdjunction (proTopology p) (Type 1)
  exact (adj.homEquiv (rep A) Y).symm_apply_apply v

theorem Kernel.pullback {v : pRep p A ⟶ Y} {w : pRep p B ⟶ Y}
    (h : Kernel v w) :
    ∃ (R : AdicSpace.{0}) (s : R ⟶ A.space) (t : R ⟶ B.space),
      ProEtale (B := A) s ∧ ProEtale (B := B) t ∧
      IsPullback ((pSpace p).map s) ((pSpace p).map t) v w := by
  obtain ⟨R, s, t, hs, ht, sound, lift⟩ := h
  refine ⟨R, s, t, hs, ht, ?_⟩
  let f : (tests p).obj R ⟶ rep A := (tests p).map s
  let g : (tests p).obj R ⟶ rep B := (tests p).map t
  have hfg (X : Aff p) (u : X.space ⟶ R) :
      (chartMap v).app (op X) (f.app (op X) ⟨u⟩) = (chartMap w).app (op X) (g.app (op X) ⟨u⟩) :=
    (chartMap_app v (X := X) (show X.space ⟶ A.space from u ≫ s)).trans
      ((congrArg value (sound X u)).trans
        (chartMap_app w (X := X) (show X.space ⟶ B.space from u ≫ t)).symm)
  have pb : IsPullback f g (chartMap v) (chartMap w) := by
    refine IsPullback.of_forall_isPullback_app fun Z ↦ ?_
    let X := Z.unop
    rw [Types.isPullback_iff]
    refine ⟨ConcreteCategory.hom_ext _ _ (fun u ↦ hfg X u.down), ?_, ?_⟩
    · rintro ⟨u⟩ ⟨k⟩ ⟨h₁, h₂⟩
      let a : X ⟶ A := show X.space ⟶ A.space from k ≫ s
      let b : X ⟶ B := show X.space ⟶ B.space from k ≫ t
      have he : pMap p a ≫ v = pMap p b ≫ w := sound X k
      exact ULift.ext ((lift X a b he).unique
        ⟨congrArg ULift.down h₁, congrArg ULift.down h₂⟩ ⟨rfl, rfl⟩)
    · rintro ⟨a⟩ ⟨b⟩ e
      have he := (chartMap_app v (X := X) a).symm.trans (e.trans (chartMap_app w (X := X) b))
      obtain ⟨u, ⟨hu, hv⟩, _⟩ := lift X a b (value.injective he)
      exact ⟨⟨u⟩, ULift.ext hu, ULift.ext hv⟩
  let ε := (sheafificationAdjunction (proTopology p) (Type 1)).counit.app Y
  refine (pb.map (sheaf (proTopology p))).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (asIso ε) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (chartMap_desc v).trans (Category.id_comp _).symm
  · exact (chartMap_desc w).trans (Category.id_comp _).symm

open ScottishSixteen.Twisted

variable (p) (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    (I : Sys) (hI : SupportIdeal I)

/-- The pro-étale quotient reflects into diamonds precisely when the orthogonal
ideal has a greatest member modulo finite sets. -/
theorem reflection_iff :
    Reflects Diamond (pGluing p F I hI).Q ↔ HasTop (orth I) := by
  refine ⟨reflection_bound p F I hI, ?_⟩
  intro h
  obtain ⟨H, hIH, hr, hmin⟩ := least_iff_orth_top.mpr h
  obtain ⟨J, rfl⟩ := realized_iff.mp hr
  let X := pGluing p F I hI
  let Z := pGluing p F (away J) (ideal_away J)
  have hZ : Diamond Z.Q := (diamond_iff p F _ _).mpr ((realized_iff_top (ideal_away J)).mp hr)
  obtain ⟨q, ⟨hl, hq⟩, _⟩ := X.extend Z.left Z.right (by rw [Z.kernel]; exact hIH)
  refine ⟨Z.Q, hZ, q, ?_⟩
  intro Y hY f
  have hsub : away J ⊆ agree p F (X.left ≫ f) (X.right ≫ f) := by
    apply Set.Subset.trans _ (saturated p F hY _ _ hI (X.post f))
    intro S hS T hT
    have hm : S ∈ away T := hmin _ hT (realized_iff.mpr ⟨T, rfl⟩) hS
    change (T ∩ S).Finite
    rw [inter_comm]
    exact hm
  obtain ⟨g, ⟨h₁, h₂⟩, hu⟩ := Z.extend (X.left ≫ f) (X.right ≫ f) hsub
  refine ⟨g, X.po.hom_ext (by rw [← Category.assoc, hl, h₁])
    (by rw [← Category.assoc, hq, h₂]), ?_⟩
  intro v hv
  exact hu _ ⟨by rw [← hl, Category.assoc, hv], by rw [← hq, Category.assoc, hv]⟩

include hI in
theorem hasCoequalizer_iff (σ : actionSpace F p I ⟶ actionSpace F p I)
    (hl : sheet F p I false ≫ σ = sheet F p I true)
    (hr : sheet F p I true ≫ σ = sheet F p I false) :
    HasCoequalizer (actionMap p F σ) (𝟙 _) ↔ HasTop (orth I) := by
  obtain ⟨q, hq, _⟩ := pro_quotient p F I hI σ hl hr
  exact (coequalizer_iff (diamonds p) _).trans
    ((reflection_iff_quotient (D := Diamond) hq).symm.trans (reflection_iff p F I hI))

/-- The two ambient quotients and the two full subcategories give
identical tests on this family of involutions. -/
theorem both_sites :
    ∃ σ : actionSpace F p I ⟶ actionSpace F p I, σ ≫ σ = 𝟙 _ ∧
      (∃ r : (pSpace p).obj (actionSpace F p I) ⟶ (pGluing p F I hI).Q,
        UniversalQuotient (fun _ ↦ True) ((pSpace p).map σ) r) ∧
      (∃ r : (space p).obj (actionSpace F p I) ⟶ (vGluing p F I hI).Q,
        UniversalQuotient (fun _ ↦ True) ((space p).map σ) r) ∧
      (Diamond (pGluing p F I hI).Q ↔ HasTop I) ∧
      (Perf.Diamond (vGluing p F I hI).Q ↔ HasTop I) ∧
      (HasCoequalizer (actionMap p F σ) (𝟙 _) ↔ HasTop (orth I)) ∧
      (HasCoequalizer (Perf.actionMap p F σ) (𝟙 _) ↔ HasTop (orth I)) := by
  obtain ⟨σ, hσ, hl, hr⟩ := involution F p I
  obtain ⟨a, ha, _⟩ := pro_quotient p F I hI σ hl hr
  obtain ⟨b, hb, _⟩ := v_quotient p F I hI σ hl hr
  exact ⟨σ, hσ, ⟨a, ha⟩, ⟨b, hb⟩, diamond_iff p F I hI, (diamond_criteria p F I hI σ hl hr).1,
    hasCoequalizer_iff p F I hI σ hl hr, Perf.hasCoequalizer_iff p F I hI σ hl hr⟩

theorem separation :
    ∃ σ : actionSpace F p omitted ⟶ actionSpace F p omitted, σ ≫ σ = 𝟙 _ ∧
      (∃ r : (pSpace p).obj (actionSpace F p omitted) ⟶ (pGluing p F omitted omitted_ideal).Q,
        UniversalQuotient (fun _ ↦ True) ((pSpace p).map σ) r) ∧
      ¬ Diamond (pGluing p F omitted omitted_ideal).Q ∧
      HasCoequalizer (actionMap p F σ) (𝟙 _) := by
  obtain ⟨σ, hσ, q, _, hd, _, hc, _⟩ := both_sites p F omitted omitted_ideal
  exact ⟨σ, hσ, q, fun h ↦ strict_separation.1 ((realized_iff_top omitted_ideal).mpr (hd.mp h)),
    hc.mpr (least_iff_orth_top.mp ⟨_, strict_separation.2⟩)⟩

end ScottishSixteen.Support.Perf.Etale
end
