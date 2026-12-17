module

public import LocalPerfectoid.Questions.Q16.Representing

/-! # Genuine perfectoid relations with local pro-étale presentations

For the model ideals the relation is the open adic subspace of the
compact profinite chart constructed in Remainder. We verify
representability on all affine perfectoid tests and exhibit both
projections locally as cofiltered limits of étale maps.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti TauCeti.AdicSpace CategoryTheory Site Set ScottishSixteen.ProfiniteChart

variable {p : ℕ} [Fact p.Prime] {A B : Aff p} {Y : Sheaf (vTopology p) (Type 1)}

theorem cofiltered_stages : IsCofiltered (Finset ℕ)ᵒᵖ := inferInstance

/-- A particular form of pro-étale atlas relation. The perfectoid open
charts in the relation admit presentations over both affine targets
with index category the opposite of the finite subsets of ℕ. -/
def ProRelation (v : vRep p A ⟶ Y) (w : vRep p B ⟶ Y) : Prop :=
  ∃ (R : AdicSpace.{0}) (s : R ⟶ A.space) (t : R ⟶ B.space),
    (∀ z : R.obj, ∃ (T : Aff p) (j : T.space ⟶ R),
      PreAdicSpace.IsOpenImmersion j.hom ∧ z ∈ range j.hom.base ∧
        PresentedEtale (X := T) (Y := A) (show T.space ⟶ A.space from j ≫ s) ∧
        PresentedEtale (X := T) (Y := B) (show T.space ⟶ B.space from j ≫ t)) ∧
    (∀ (X : Aff p) (g : X.space ⟶ R),
      vMap p (X := X) (Y := A) (show X.space ⟶ A.space from g ≫ s) ≫ v =
        vMap p (X := X) (Y := B) (show X.space ⟶ B.space from g ≫ t) ≫ w) ∧
    ∀ (X : Aff p) (a : X ⟶ A) (b : X ⟶ B), vMap p a ≫ v = vMap p b ≫ w →
      ∃! g : X.space ⟶ R, g ≫ s = (Perf.forget p).map a ∧ g ≫ t = (Perf.forget p).map b

theorem ProRelation.represented {v : vRep p A ⟶ Y} {w : vRep p B ⟶ Y} (h : ProRelation v w) :
    Represented v w := by
  obtain ⟨R, s, t, ho, hst⟩ := h
  refine ⟨R, s, t, ?_, hst⟩
  intro z
  obtain ⟨T, j, hj, hz, _⟩ := ho z
  exact ⟨T, j, hj, hz⟩

def ProPresentation (Y : Sheaf (vTopology p) (Type 1)) : Prop :=
  ∃ (ι : Type) (A : ι → Aff p) (v : ∀ i, vRep p (A i) ⟶ Y),
    Covers A v ∧ ∀ i j, ProRelation (v i) (v j)

theorem ProPresentation.presentation (h : ProPresentation Y) : HasPresentation Y := by
  obtain ⟨ι, U, v, hv, hr⟩ := h
  exact ⟨ι, U, v, hv, fun i j ↦ (hr i j).represented⟩

namespace Remainder

variable (p) (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    (J : Set ℕ) (v w : vRep p (profinite p F K) ⟶ Y)

theorem in_away {A : Set ℕ} (hA : A.Finite) : Jᶜ ∪ A ∈ away J :=
  hA.subset (by rintro n ⟨h | h, hn⟩; exact (h hn).elim; exact h)

theorem pro_relation
    (r : Y ⟶ vRep p (profinite p F K)) (hv : v ≫ r = 𝟙 _) (hw : w ≫ r = 𝟙 _)
    (he : agrees p F v w = away J) : ProRelation v w := by
  refine ⟨model p F J, down p F J, down p F J, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨d, hd⟩ := cover J _ (basePoint_mem p F J z)
    obtain ⟨i, hi, hπ, hr⟩ := chart_lift p F J d.finite_toSet
    refine ⟨closed p F (Jᶜ ∪ (d : Set ℕ)), i, hi, hr _ hd, ?_⟩
    suffices H : PresentedEtale (X := closed p F (Jᶜ ∪ (d : Set ℕ))) (Y := profinite p F K)
        (show chart F p _ ⟶ chart F p K from i ≫ down p F J) from ⟨H, H⟩
    erw [hπ]
    exact pro_probe p F _
  · intro X g
    obtain ⟨A, hA, ha⟩ := bounded_range p F J g
    obtain ⟨i, hi, hπ, hr⟩ := chart_lift p F J hA
    obtain ⟨u, rfl⟩ := (exists_comp_eq_iff_of_isOpenImmersion i g).mpr
      (range_subset_iff.mpr fun x ↦ hr _ (ha x))
    have hm : vMap p (inc p F (Jᶜ ∪ A)) ≫ v = vMap p (inc p F (Jᶜ ∪ A)) ≫ w :=
      he.ge (in_away J hA)
    let k : X ⟶ closed p F (Jᶜ ∪ A) := u
    have hk := congrArg (vMap p k ≫ ·) hm
    unfold vMap at hk
    rw [section_comp_assoc, section_comp_assoc] at hk
    erw [Category.assoc, hπ]
    exact hk
  · intro X a b h
    have hdiag : a = b := by
      apply vMap_injective
      have h' := congrArg (· ≫ r) h
      rwa [Category.assoc, Category.assoc, hv, hw, Category.comp_id, Category.comp_id] at h'
    subst b
    let A := principalImage p F a ∩ J
    have hA : A.Finite :=
      (show principalImage p F a ∈ away J from he.le
        (principal_mem p F v w (he.ge ((ideal_away J).fin finite_empty)) a h))
    obtain ⟨i, hi, hπ, _⟩ := chart_lift p F J hA
    obtain ⟨u, hu⟩ := probe_factor p F a (A := Jᶜ ∪ A) (fun z n hn ↦ by
      by_cases hj : n ∈ J
      · exact Or.inr ⟨⟨z, hn.symm⟩, hj⟩
      · exact Or.inl hj)
    let g := (Perf.forget p).map u ≫ i
    have hg : g ≫ down p F J = (Perf.forget p).map a := by
      unfold g
      erw [Category.assoc, hπ]
      exact congrArg (Perf.forget p).map hu
    exact ⟨g, ⟨hg, hg⟩, fun k hk ↦ unique p F J k g (hk.1.trans hg.symm)⟩

end Remainder
end ScottishSixteen.Support.Perf
end
