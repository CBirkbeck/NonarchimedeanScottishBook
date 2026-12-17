module

public import LocalPerfectoid.Questions.Q16.Separated
public import LocalPerfectoid.Questions.Q16.Coequalizer

/-! # The two sheaf quotients of the same twisted involution

We compute the criterion in the original pro-étale category. Equality
on a pair of actual test arrows to the presenting charts is unchanged
on passing to the v-site, whence so is the diamond criterion.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Etale

open TauCeti CategoryTheory Limits Site Set Opposite ScottishSixteen.Twisted
open ScottishSixteen.ProfiniteChart

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    (I : Sys) (hI : SupportIdeal I)

abbrev quotientPre :=
  let e := (Site.sub (inc p F) I).ι
  pushout e e

theorem send_leg (i : Bool) :
    send (P := quotientPre p F I) (leg p F I hI i) = vleg p F I hI i := by
  let e := (Site.sub (inc p F) I).ι
  cases i
  · exact send_map (pushout.inl e e)
  · exact send_map (pushout.inr e e)

theorem legs_effective :
    EffectiveEpiFamily (fun _ : Bool ↦ pRep p (profinite p F K)) (leg p F I hI) :=
  pushout_effective (pGluing p F I hI).po

include hI in
theorem separated (X : Aff p) :
    Function.Injective (send (P := quotientPre p F I) (A := X)) := by
  let w : Bool → (pRep p (profinite p F K) ⟶ (sheaf (proTopology p)).obj (quotientPre p F I)) :=
    leg p F I hI
  have h : EffectiveEpiFamily (fun _ : Bool ↦ pRep p (profinite p F K)) w :=
    legs_effective p F I hI
  apply send_injective w
  unfold w
  intro T i j a b
  rw [send_leg, send_leg]
  exact (legs_iff p F I hI i j a b).mpr

theorem vleg_relation (ht : HasTop I) (i j : Bool) :
    DiamondRelation (vleg p F I hI i) (vleg p F I hI j) := by
  let Q := vGluing p F I hI
  let r := Q.po.desc (𝟙 _) (𝟙 _) rfl
  have hl : Q.left ≫ r = 𝟙 _ := Q.po.inl_desc _ _ _
  have hr : Q.right ≫ r = 𝟙 _ := Q.po.inr_desc _ _ _
  have hd (a : vRep p (profinite p F K) ⟶ Q.Q) : agrees p F a a = away ∅ := by
    ext S
    exact iff_of_true rfl (finite_empty.inter_of_right S)
  have hx : agrees p F Q.right Q.left = I :=
    by refine Eq.trans ?_ Q.kernel; exact Set.ext fun _ ↦ eq_comm
  obtain ⟨J, hJ⟩ := realized_iff.mp ((realized_iff_top hI).mpr ht)
  cases i <;> cases j
  · exact (Remainder.pro_relation p F ∅ _ _ r hl hl (hd Q.left)).diamond
  · exact (Remainder.pro_relation p F J _ _ r hl hr (Q.kernel.trans hJ)).diamond
  · exact (Remainder.pro_relation p F J _ _ r hr hl (hx.trans hJ)).diamond
  · exact (Remainder.pro_relation p F ∅ _ _ r hr hr (hd Q.right)).diamond

theorem diamond_iff :
    Diamond (pGluing p F I hI).Q ↔ HasTop I := by
  constructor
  · intro h
    have hv : Perf.Diamond (vGluing p F I hI).Q :=
      Diamond.to_v (P := quotientPre p F I) h (separated p F I hI)
    exact (atlas_iff p F I hI).mp hv.presentation.atlas
  · intro h
    refine ⟨Bool, fun _ ↦ profinite p F K, leg p F I hI, legs_effective p F I hI, ?_⟩
    intro i j
    exact Kernel.of_v (fun X a b ↦ legs_iff p F I hI i j a b) (vleg_relation p F I hI h i j)

theorem simultaneous :
    ∃ σ : actionSpace F p I ⟶ actionSpace F p I, σ ≫ σ = 𝟙 _ ∧
      (∃ r : (pSpace p).obj (actionSpace F p I) ⟶ (pGluing p F I hI).Q,
        UniversalQuotient (fun _ ↦ True) ((pSpace p).map σ) r) ∧
      (∃ r : (space p).obj (actionSpace F p I) ⟶ (vGluing p F I hI).Q,
        UniversalQuotient (fun _ ↦ True) ((space p).map σ) r) ∧
      (Diamond (pGluing p F I hI).Q ↔ HasTop I) ∧
      (Perf.Diamond (vGluing p F I hI).Q ↔ HasTop I) ∧
      (HasCoequalizer (actionMap p F σ) (𝟙 _) ↔ HasTop (orth I)) := by
  obtain ⟨σ, hσ, hl, hr⟩ := involution F p I
  obtain ⟨a, ha, _⟩ := pro_quotient p F I hI σ hl hr
  obtain ⟨b, hb, _⟩ := v_quotient p F I hI σ hl hr
  exact ⟨σ, hσ, ⟨a, ha⟩, ⟨b, hb⟩, diamond_iff p F I hI, (diamond_criteria p F I hI σ hl hr).1,
    hasCoequalizer_iff p F I hI σ hl hr⟩

end ScottishSixteen.Support.Perf.Etale
end
