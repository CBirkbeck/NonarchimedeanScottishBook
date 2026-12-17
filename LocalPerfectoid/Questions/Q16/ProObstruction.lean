module

public import LocalPerfectoid.Questions.Q16.ProBound

/-! # No coequalizer in pro-étale diamonds

We use comparison maps only to the explicit quotient models. This
avoids assuming every pro-étale diamond is already a v-sheaf.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Etale

open TauCeti CategoryTheory Limits Site Set ScottishSixteen.Twisted

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    (I : Sys) (hI : SupportIdeal I)

theorem reflection_bound (h : Reflects Diamond (pGluing p F I hI).Q) :
    HasTop (orth I) := by
  let X := pGluing p F I hI
  obtain ⟨Q, hQ, q, hq⟩ := h
  let a := X.left ≫ q
  let b := X.right ≫ q
  have hi : TestsIdeal p F a b (orth (orth I)) := by
    intro W u hu J hJ
    let Z := pGluing p F (away J) (ideal_away J)
    have hd : Diamond Z.Q := (diamond_iff p F _ _).mpr
      ((realized_iff_top (ideal_away J)).mp (realized_iff.mpr ⟨J, rfl⟩))
    obtain ⟨f, ⟨hl, hr⟩, _⟩ := X.extend Z.left Z.right (by rw [Z.kernel]; exact hJ)
    obtain ⟨g, hg, _⟩ := hq _ hd f
    have he : pMap p u ≫ Z.left = pMap p u ≫ Z.right := by
      unfold a b at hu
      rw [← hl, ← hr, ← hg, ← Category.assoc X.left, ← Category.assoc X.right,
        ← Category.assoc (pMap p u) (X.left ≫ q), ← Category.assoc (pMap p u) (X.right ≫ q), hu]
    have hv := change_forward p F (away J) (ideal_away J) u u he
    let V := vGluing p F (away J) (ideal_away J)
    have hs : principalImage p F u ∈ away J := V.kernel.le
      (principal_mem p F V.left V.right (V.kernel.ge ((ideal_away J).fin finite_empty)) u hv)
    change (J ∩ principalImage p F u).Finite
    rw [inter_comm]
    exact hs
  have hsub : I ⊆ agree p F a b := X.post q
  obtain ⟨T, hT, hfin⟩ := dominates p F a b hQ hi (support_orth _) (hsub (hI.fin finite_empty))
  refine ⟨Tᶜ, ?_, ?_⟩
  · intro S hs
    exact hfin S (hsub hs)
  · intro J hJ
    rw [Set.sdiff_compl]
    exact hT hJ

variable (σ : actionSpace F p I ⟶ actionSpace F p I)
    (hl : sheet F p I false ≫ σ = sheet F p I true)
    (hr : sheet F p I true ≫ σ = sheet F p I false)

include hI hl hr

theorem necessary (h : HasCoequalizer (actionMap p F σ) (𝟙 _)) : HasTop (orth I) := by
  obtain ⟨_, hq, _⟩ := pro_quotient p F I hI σ hl hr
  exact reflection_bound p F I hI ((reflection_iff_quotient hq).mpr
    ((coequalizer_iff (diamonds p) _).mp h))

theorem sufficient (h : HasTop I) : HasCoequalizer (actionMap p F σ) (𝟙 _) := by
  obtain ⟨q, hq, _⟩ := pro_quotient p F I hI σ hl hr
  refine (coequalizer_iff (diamonds p) _).mpr ⟨_, (diamond_iff p F I hI).mpr h, q, hq.1, ?_⟩
  exact fun Y _ ↦ hq.2 Y trivial

theorem countable_iff {A : ℕ → Set ℕ} (hA : Monotone A)
    (ha : ∀ n, A n ∈ I) (hco : ∀ S ∈ I, ∃ n, S ⊆ A n) :
    HasCoequalizer (actionMap p F σ) (𝟙 _) ↔ HasTop I :=
  ⟨fun h ↦ (countable_criteria hI hA ha hco).mp (necessary p F I hI σ hl hr h),
    sufficient p F I hI σ hl hr⟩

omit hI hl hr

theorem involution_no_coequalizer :
    ∃ τ : source p F boundedRows ⟶ source p F boundedRows,
      τ ≫ τ = 𝟙 _ ∧ τ ≠ 𝟙 _ ∧ ¬ HasCoequalizer τ (𝟙 _) := by
  obtain ⟨σ, hσ, hl, hr⟩ := involution F p boundedRows
  let τ := actionMap p F σ
  have hs : τ ≫ τ = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    change (pSpace p).map σ ≫ (pSpace p).map σ = 𝟙 _
    rw [← (pSpace p).map_comp, hσ, (pSpace p).map_id]
  have hn : ¬ HasCoequalizer τ (𝟙 _) :=
    fun h ↦ orth_boundedRows_not_top (necessary p F _ boundedRows_ideal σ hl hr h)
  refine ⟨τ, hs, ?_, hn⟩
  intro h
  apply hn
  rw [h]
  infer_instance

end ScottishSixteen.Support.Perf.Etale
end
