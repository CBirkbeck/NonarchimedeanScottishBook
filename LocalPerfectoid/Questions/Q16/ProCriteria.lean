module

public import LocalPerfectoid.Questions.Q16.ProRelation

/-! # Quotient criteria with actual representing spaces

All models required by the positive implications have pairwise
relations represented by perfectoid spaces with explicit pro-étale
presentations of their projections. In the negative implications it
suffices that the atlas relations are representable.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti CategoryTheory Site Set ScottishSixteen.Twisted

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]

theorem model_pro {I : Sys} (hI : SupportIdeal I) (ht : HasTop I) :
    ProPresentation (vGluing p F I hI).Q := by
  let Q := vGluing p F I hI
  let r := Q.po.desc (𝟙 _) (𝟙 _) rfl
  have hl : Q.left ≫ r = 𝟙 _ := Q.po.inl_desc _ _ _
  have hr : Q.right ≫ r = 𝟙 _ := Q.po.inr_desc _ _ _
  let v (i : Bool) := if i then Q.right else Q.left
  have hsame (a : vRep p (profinite p F K) ⟶ Q.Q) : agrees p F a a = away ∅ := by
    ext S
    exact iff_of_true rfl (finite_empty.inter_of_right S)
  have hcross : agrees p F Q.right Q.left = I :=
    by refine Eq.trans ?_ Q.kernel; exact Set.ext fun _ ↦ eq_comm
  obtain ⟨J, hJ⟩ := realized_iff.mp ((realized_iff_top hI).mpr ht)
  refine ⟨Bool, fun _ ↦ profinite p F K, v, gluing_cover p F I hI, ?_⟩
  intro i j
  cases i <;> cases j
  · exact Remainder.pro_relation p F ∅ _ _ r hl hl (hsame Q.left)
  · exact Remainder.pro_relation p F J _ _ r hl hr (Q.kernel.trans hJ)
  · exact Remainder.pro_relation p F J _ _ r hr hl (hcross.trans hJ)
  · exact Remainder.pro_relation p F ∅ _ _ r hr hr (hsame Q.right)

variable {D : Sheaf (vTopology p) (Type 1) → Prop}
    (lower : ∀ Y, ProPresentation Y → D Y)
    (upper : ∀ Y, D Y → Nonempty (Atlas Y))

include lower upper

theorem presentation_tests : Tests (c (J := vTopology p) p F) D where
  geometric := by
    intro Y hY a b h
    obtain ⟨M⟩ := upper _ hY
    exact Atlas.geometric p M F a b h
  models J := ⟨vGluing p F _ (ideal_away J), lower _ (model_pro p F (ideal_away J)
    ((realized_iff_top (ideal_away J)).mp (realized_iff.mpr ⟨J, rfl⟩)))⟩

theorem sheaf_criterion (I : Sys) (hI : SupportIdeal I) :
    D (vGluing p F I hI).Q ↔ HasTop I :=
  ⟨fun h ↦ (atlas_iff p F I hI).mp (upper _ h), fun h ↦ lower _ (model_pro p F hI h)⟩

theorem quotient_criteria (I : Sys) (hI : SupportIdeal I)
    (σ : actionSpace F p I ⟶ actionSpace F p I)
    (hl : sheet F p I false ≫ σ = sheet F p I true)
    (hr : sheet F p I true ≫ σ = sheet F p I false) :
    (D (vGluing p F I hI).Q ↔ HasTop I) ∧
    ((∃ (Q : Sheaf (vTopology p) (Type 1)) (_ : D Q)
      (r : (space p).obj (actionSpace F p I) ⟶ Q),
      UniversalQuotient D ((space p).map σ) r) ↔ HasTop (orth I)) :=
  ⟨sheaf_criterion p F lower upper I hI,
    categorical_criterion p F I hI σ hl hr (presentation_tests p F lower upper)⟩

omit lower upper

theorem pro_criteria (I : Sys) (hI : SupportIdeal I)
    (σ : actionSpace F p I ⟶ actionSpace F p I)
    (hl : sheet F p I false ≫ σ = sheet F p I true)
    (hr : sheet F p I true ≫ σ = sheet F p I false) :
    (ProPresentation (vGluing p F I hI).Q ↔ HasTop I) ∧
    ((∃ (Q : Sheaf (vTopology p) (Type 1)) (_ : ProPresentation Q)
      (r : (space p).obj (actionSpace F p I) ⟶ Q),
      UniversalQuotient ProPresentation ((space p).map σ) r) ↔ HasTop (orth I)) :=
  quotient_criteria p F (fun _ h ↦ h) (fun _ h ↦ h.presentation.atlas) I hI σ hl hr

end ScottishSixteen.Support.Perf
end
