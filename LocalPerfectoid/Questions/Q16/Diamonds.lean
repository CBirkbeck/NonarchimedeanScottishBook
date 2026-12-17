module

public import LocalPerfectoid.Questions.Q16.Source

/-! # Effective pro-étale atlases on the affinoid perfectoid v-site

We allow all small cofiltered diagrams, arbitrary affinoid perfectoid
open neighbourhoods in source and target, and independent presentations
of the two projections. The relation is tested on all affinoid perfectoid
pairs, with no hypothesis that the diagonal is quasi-compact.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti CategoryTheory Limits Site Set ScottishSixteen.Twisted

variable {p : ℕ} [Fact p.Prime] {A B : Aff p} {Y : Sheaf (vTopology p) (Type 1)}

/-- Scholze, Étale cohomology of diamonds, Definition 7.8(i), on the affinoid basis. -/
def AffinoidProEtale (f : A ⟶ B) : Prop :=
  ∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I)
      (D : I ⥤ Aff p) (c : Cone D) (e : c.pt ≅ A)
      (d : ∀ i, D.obj i ⟶ B), Nonempty (IsLimit c) ∧
    (∀ i, AdicSpace.IsEtaleLocalDescription ((Perf.forget p).map (d i))) ∧
    (∀ {i j} (h : i ⟶ j), D.map h ≫ d j = d i) ∧
    ∀ i, c.π.app i ≫ d i = e.hom ≫ f

theorem PresentedEtale.pro {f : A ⟶ B} (hf : PresentedEtale f) : AffinoidProEtale f :=
  ⟨(Finset ℕ)ᵒᵖ, inferInstance, cofiltered_stages, hf⟩

/-- Definition 7.8(ii) for a target chart. -/
def ProEtale {R : AdicSpace.{0}} (f : R ⟶ B.space) : Prop :=
  ∀ z : R.obj, ∃ (U V : Aff p) (u : U.space ⟶ R) (v : V.space ⟶ B.space) (g : U ⟶ V),
    PreAdicSpace.IsOpenImmersion u.hom ∧ z ∈ range u.hom.base ∧
      PreAdicSpace.IsOpenImmersion v.hom ∧ u ≫ f = (Perf.forget p).map g ≫ v ∧ AffinoidProEtale g

/-- The pairwise relation of an atlas is perfectoid with pro-étale projections.
The last two clauses express its pullback property on the affinoid basis. -/
def DiamondRelation (v : vRep p A ⟶ Y) (w : vRep p B ⟶ Y) : Prop :=
  ∃ (R : AdicSpace.{0}) (s : R ⟶ A.space) (t : R ⟶ B.space),
    ProEtale (B := A) s ∧ ProEtale (B := B) t ∧
    (∀ (X : Aff p) (g : X.space ⟶ R),
      vMap p (X := X) (Y := A) (show X.space ⟶ A.space from g ≫ s) ≫ v =
        vMap p (X := X) (Y := B) (show X.space ⟶ B.space from g ≫ t) ≫ w) ∧
    ∀ (X : Aff p) (a : X ⟶ A) (b : X ⟶ B), vMap p a ≫ v = vMap p b ≫ w →
      ∃! g : X.space ⟶ R, g ≫ s = (Perf.forget p).map a ∧ g ≫ t = (Perf.forget p).map b

theorem ProRelation.diamond {v : vRep p A ⟶ Y} {w : vRep p B ⟶ Y} (h : ProRelation v w) :
    DiamondRelation v w := by
  obtain ⟨R, s, t, hc, hst⟩ := h
  refine ⟨R, s, t, ?_, ?_, hst⟩
  · intro z
    obtain ⟨U, u, hu, hz, hs, _⟩ := hc z
    exact ⟨U, A, u, 𝟙 _, show U.space ⟶ A.space from u ≫ s, hu, hz, inferInstance,
      (Category.comp_id _).symm, hs.pro⟩
  · intro z
    obtain ⟨U, u, hu, hz, _, ht⟩ := hc z
    exact ⟨U, B, u, 𝟙 _, show U.space ⟶ B.space from u ≫ t, hu, hz, inferInstance,
      (Category.comp_id _).symm, ht.pro⟩

theorem DiamondRelation.represented {v : vRep p A ⟶ Y} {w : vRep p B ⟶ Y}
    (h : DiamondRelation v w) : Represented v w := by
  obtain ⟨R, s, t, hs, _, hst⟩ := h
  refine ⟨R, s, t, ?_, hst⟩
  intro z
  obtain ⟨U, _, u, _, _, hu, hz, _⟩ := hs z
  exact ⟨U, u, hu, hz⟩

/-- Diamond via a perfectoid atlas on the v-site. This is the affinoid
form of a quotient by a pro-étale equivalence relation. -/
def Diamond (Y : Sheaf (vTopology p) (Type 1)) : Prop :=
  ∃ (ι : Type) (A : ι → Aff p) (v : ∀ i, vRep p (A i) ⟶ Y),
    Covers A v ∧ ∀ i j, DiamondRelation (v i) (v j)

theorem ProPresentation.diamond (h : ProPresentation Y) : Diamond Y := by
  obtain ⟨ι, A, v, hv, hrel⟩ := h
  exact ⟨ι, A, v, hv, fun i j ↦ (hrel i j).diamond⟩

theorem Diamond.presentation (h : Diamond Y) : HasPresentation Y := by
  obtain ⟨ι, A, v, hv, hrel⟩ := h
  exact ⟨ι, A, v, hv, fun i j ↦ (hrel i j).represented⟩

variable (p) (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]

theorem diamond_criteria (I : Sys) (hI : SupportIdeal I)
    (σ : actionSpace F p I ⟶ actionSpace F p I)
    (hl : sheet F p I false ≫ σ = sheet F p I true)
    (hr : sheet F p I true ≫ σ = sheet F p I false) :
    (Diamond (vGluing p F I hI).Q ↔ HasTop I) ∧
    ((∃ (Q : Sheaf (vTopology p) (Type 1)) (_ : Diamond Q)
      (r : (space p).obj (actionSpace F p I) ⟶ Q),
      UniversalQuotient Diamond ((space p).map σ) r) ↔ HasTop (orth I)) :=
  quotient_criteria p F (fun _ h ↦ h.diamond) (fun _ h ↦ h.presentation.atlas) I hI σ hl hr

end ScottishSixteen.Support.Perf
end
