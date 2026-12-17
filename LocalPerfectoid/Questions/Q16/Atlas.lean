module

public import LocalPerfectoid.Questions.Q16.RelationBound
public import LocalPerfectoid.Questions.Q16.Ambient

/-! # The equalizer test for targets with a representable atlas relation

We do not need a strictly totally disconnected atlas. Work over a
finite joint lifting cover of the two maps. For each test above the
base, finitely many relation charts suffice to control every agreeing
probe up to a finite set. The union of the resulting bounds is itself
an agreeing probe.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti CategoryTheory Site Set

variable {p : ℕ} [Fact p.Prime] {Y : Sheaf (vTopology p) (Type 1)}

/-- An epimorphic family in the language of v-local lifts on the affinoid site. -/
def Covers {ι : Type} (A : ι → Aff p) (v : ∀ i, vRep p (A i) ⟶ Y) : Prop :=
  ∀ (X : Aff p) (a : vRep p X ⟶ Y),
    ∃ (J : Type) (_ : Finite J) (Z : J → Aff p) (q : ∀ j, Z j ⟶ X),
      (∀ j, ∃ i, ∃ t : Z j ⟶ A i, vMap p (q j) ≫ a = vMap p t ≫ v i) ∧
      ∀ x, ∃ j, x ∈ range (ptMap (q j))

/-- A v-cover by affinoid perfectoid charts and open affinoid covers of
the pairwise relations. In particular we do not require that either
projection of the relation be pro-étale. -/
structure Atlas (Y : Sheaf (vTopology p) (Type 1)) where
  ι : Type
  A : ι → Aff p
  v : ∀ i, vRep p (A i) ⟶ Y
  covers : Covers A v
  rel : ∀ i j, RelationCover (v i) (v j)

def HasPresentation (Y : Sheaf (vTopology p) (Type 1)) : Prop :=
  ∃ (ι : Type) (A : ι → Aff p) (v : ∀ i, vRep p (A i) ⟶ Y),
    Covers A v ∧ ∀ i j, Represented (v i) (v j)

theorem HasPresentation.atlas (h : HasPresentation Y) : Nonempty (Atlas Y) := by
  obtain ⟨ι, A, v, hv, hr⟩ := h
  exact ⟨⟨ι, A, v, hv, fun i j ↦ Classical.choice (hr i j).cover⟩⟩

variable (M : Atlas Y)

theorem Atlas.pair (X : Aff p) (a b : vRep p X ⟶ Y) :
    ∃ (J : Type) (_ : Finite J) (Z : J → Aff p) (q : ∀ j, Z j ⟶ X),
      (∀ j, ∃ i k, ∃ (u : Z j ⟶ M.A i) (v : Z j ⟶ M.A k),
        vMap p (q j) ≫ a = vMap p u ≫ M.v i ∧ vMap p (q j) ≫ b = vMap p v ≫ M.v k) ∧
      ∀ x, ∃ j, x ∈ range (ptMap (q j)) := by
  obtain ⟨I, hI, W, f, ha, hf⟩ := M.covers X a
  choose J hJ Z g hb hg using fun i ↦ M.covers (W i) (vMap p (f i) ≫ b)
  refine ⟨Σ i, J i, inferInstance, fun t ↦ Z t.1 t.2, fun t ↦ g t.1 t.2 ≫ f t.1, ?_, ?_⟩
  · rintro ⟨i, j⟩
    obtain ⟨s, u, hu⟩ := ha i
    obtain ⟨t, v, hv⟩ := hb i j
    refine ⟨s, t, g i j ≫ u, v, ?_, ?_⟩
    · unfold vMap at hu ⊢
      rw [← section_comp, Category.assoc, hu, section_comp_assoc]
    · unfold vMap at hv ⊢
      rw [section_comp_assoc] at hv
      exact hv
  · intro x
    obtain ⟨i, y, rfl⟩ := hf x
    obtain ⟨j, z, rfl⟩ := hg i y
    exact ⟨⟨i, j⟩, z, rfl⟩

variable (p) (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    (a b : vRep p (profinite p F K) ⟶ Y)
    (h : ∀ S : Set ℕ, S.Finite → S ∈ agrees p F a b)

include M h

theorem Atlas.top : HasTop (agrees p F a b) := by
  classical
  have hI := ideal_agrees p F a b h
  obtain ⟨J, hJ, Z, q, hl, hq⟩ := M.pair _ a b
  have hloc (i : J) : ∃ T ∈ agrees p F a b, ∀ S ∈ agrees p F a b,
      ((S ∩ principalImage p F (q i)) \ T).Finite := by
    obtain ⟨s, t, u, v, hu, hv⟩ := hl i
    exact relation_bound p F a b hI (q i) u v hu hv (M.rel s t)
  choose T hT hfin using hloc
  refine ⟨⋃ i, T i, Site.union_mem hI T hT, ?_⟩
  intro S hS
  apply (Set.finite_iUnion fun i ↦ hfin i S hS).subset
  rintro n ⟨hn, ht⟩
  obtain ⟨i, z, hz⟩ := hq (ProfiniteChart.points F p K (pt n))
  refine mem_iUnion.mpr ⟨i, ⟨hn, ⟨z, ?_⟩⟩, fun he ↦ ht (mem_iUnion.mpr ⟨i, he⟩)⟩
  exact (congrArg (ProfiniteChart.points F p K).symm hz).trans
    ((ProfiniteChart.points F p K).symm_apply_apply _)

theorem Atlas.geometric : LocalEqualizer (c (J := vTopology p) p F) a b := by
  obtain ⟨L, t, h₂, hd, hc, e, he, hb, _, hs⟩ := (realized_iff_top (ideal_agrees p F a b h)).mpr
    (Atlas.top p M F a b h)
  refine ⟨L, t, hc, e, he, hb, ?_⟩
  intro S
  have : CompactSpace ↥(piece S) := isCompact_iff_compactSpace.mp (piece_closed S).isCompact
  rw [lift_iff (T := ↥(piece S)) he hb continuous_subtypeVal, Subtype.range_coe]
  exact (show S ∈ agrees p F a b ↔ S ∈ supports e from by rw [hs])

omit M h

/-- An obstruction stronger than failure to admit an atlas with
pro-étale relation projections. -/
theorem no_atlas {I : Sys} (hI : SupportIdeal I) (ht : ¬ HasTop I) :
    IsEmpty (Atlas (vGluing p F I hI).Q) := by
  constructor
  intro N
  let Q := vGluing p F I hI
  have htop := Atlas.top p N F Q.left Q.right (fun _ h ↦ Q.kernel.ge (hI.fin h))
  apply ht
  rw [← Q.kernel]
  exact htop

theorem no_presentation :
    ¬ HasPresentation (vGluing p F omitted omitted_ideal).Q := by
  intro hh
  obtain ⟨N⟩ := hh.atlas
  exact (no_atlas p F omitted_ideal (fun ht ↦ strict_separation.1
    ((realized_iff_top omitted_ideal).mpr ht))).false N

end ScottishSixteen.Support.Perf
end
