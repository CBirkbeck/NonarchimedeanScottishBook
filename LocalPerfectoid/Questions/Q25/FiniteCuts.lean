module
public import LocalPerfectoid.Questions.Q25.PairFinite
public import LocalPerfectoid.Questions.Q25.TowerCover
public import LocalPerfectoid.Questions.Q09.LaurentTree

/-! # Reduction of affine inverse-image towers to individual Laurent cuts -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishNine.LaurentTree

set_option maxHeartbeats 1400000

section
variable {X Y : AdicSpace.{0}}

/-- The pullback of a rational subdomain lying in an open with affinoid
preimage is affinoid. The two charts need not agree. -/
theorem rational_inside {A B : PreAdicSpace.{0}} (f : A ⟶ B)
    (a : AffineOpen A) (b d : AffineOpen B)
    (h : Set.range a.j.base = f.base ⁻¹' Set.range d.j.base)
    (hd : d.U ≤ b.U) (W : Opens (spa b.S.plus)) (hW : W ∈ spaRationalOpens b.S.plus)
    (hw : b.j.base '' (W : Set (spa b.S.plus)) ⊆ Set.range d.j.base) :
    ∃ c : AffineOpen A, Set.range c.j.base = f.base ⁻¹' (b.j.base '' (W : Set (spa b.S.plus))) := by
  let g := IsOpenImmersion.lift b.j d.j hd
  have he : g ≫ b.j = d.j := IsOpenImmersion.lift_fac _ _ _
  have e (x : d.A) : b.j.base (g.base x) = d.j.base x :=
    congrArg (fun k ↦ k.base x) he
  obtain ⟨c,hc⟩ := AffineOpen.rational_inverse f a d h _ (d.comap_rational b g W hW)
  refine ⟨c,hc.trans (congrArg (Set.preimage f.base) ?_)⟩
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨g.base u,hu,e u⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨z,hz⟩ := hw (Set.mem_image_of_mem b.j.base hu)
    have : g.base z = u := b.j.isOpenEmbedding.injective ((e z).trans hz)
    exact ⟨z,show g.base z ∈ W by rw [this]; exact hu,hz⟩

/-- Affinoid inverse image of a prescribed rational presentation. -/
def PullsBack (f : X ⟶ Y) (b : AffineOpen Y.obj) (p : b.Q.Presentation) :=
  ∃ a : AffineOpen X.obj, Set.range a.j.base = f.hom.base ⁻¹' (b.j.base '' domain b.S.plus p)

/-- Inside any complete analytic affinoid of the target, a finite morphism
has an open cover over which all subordinate rational opens of the
original chart have full affinoid inverse images. -/
theorem finite_rational_local (f : X ⟶ Y) (hf : AdicSpace.IsFinite f)
    (b : AffineOpen Y.obj) (z : spa b.S.plus) :
    ∃ V : Set (spa b.S.plus), IsOpen V ∧ z ∈ V ∧
      ∀ p : b.Q.Presentation, Admissible p → domain b.S.plus p ⊆ V → PullsBack f b p := by
  have hz : b.j.base z ∈ Y.obj.analyticPoints := by
    apply mapsTo_analyticPoints_of_isOpenImmersion b.j
    unfold aff
    rw [analyticPoints_presentationLimitPreAdicSpace_of_isTateRing]
    trivial
  obtain ⟨d,hd,hle,a,ha⟩ := finite_basis f hf _ hz b.U (Set.mem_range_self z)
  refine ⟨b.j.base ⁻¹' d.U,d.U.isOpen.preimage (map_continuous _),hd,?_⟩
  intro p hp hpr
  have e : domain b.S.plus p = (opens b.S.plus p : Set (spa b.S.plus)) :=
    Set.ext fun x ↦ (mem_opens _ _ _).symm
  rw [e] at hpr
  unfold PullsBack
  rw [e]
  exact rational_inside f.hom a b d ha hle _ (spaBasicOpen_mem_spaRationalOpens hp)
    (Set.image_subset_iff.mpr hpr)

/-- All leaves and overlap leaves in some finite Laurent refinement
have affinoid inverse image. This needs no gluing hypothesis. -/
theorem finite_tree (f : X ⟶ Y) (hf : AdicSpace.IsFinite f)
    (b : AffineOpen Y.obj) [Nonempty (spa b.S.plus)] :
    ∃ V : spa b.S.plus → Set (spa b.S.plus),
      Refines b.S.plus V (Huber.PairOfDefinition.Presentation.trivial b.Q) ∧
      ∀ p : b.Q.Presentation, Admissible p → ∀ i, domain b.S.plus p ⊆ V i → PullsBack f b p := by
  choose V ho hz hh using finite_rational_local f hf b
  have hc : domain b.S.plus (Huber.PairOfDefinition.Presentation.trivial b.Q) ⊆ ⋃ i, V i :=
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x,hz x⟩
  exact ⟨V,tree b.S.plus V (admissible_trivial b.Q) ho hc,fun p hp i ↦ hh i p hp⟩

end

/-- For a finite self-map it suffices, and is necessary, to glue
affinoid inverse images over one binary Laurent cut at a time. -/
theorem affinePullback_iff_cuts {X : AdicSpace.{0}} (f : X ⟶ X) (hf : AdicSpace.IsFinite f) :
    AffinePullback f.hom ↔ ∀ b : AffineOpen X.obj, Cuts b.S.plus (PullsBack f b) := by
  constructor
  · intro h b p _ _ _ hp _ _ _ _ _
    obtain ⟨a,ha⟩ := h b
    unfold PullsBack
    rw [show domain b.S.plus p = (opens b.S.plus p : Set (spa b.S.plus)) from
      Set.ext fun x ↦ (mem_opens _ _ _).symm]
    exact AffineOpen.rational_inverse f.hom a b ha _ (spaBasicOpen_mem_spaRationalOpens hp)
  · intro h b
    cases isEmpty_or_nonempty (spa b.S.plus) with
    | inl he =>
      have : IsEmpty b.A := he
      have hb : Set.range b.j.base = ∅ := Set.range_eq_empty _
      exact ⟨b,by rw [hb,Set.preimage_empty]⟩
    | inr he =>
      obtain ⟨V,ht,hl⟩ := finite_tree f hf b
      have hh := Refines.descend _ _ ht _ (h b) (admissible_trivial b.Q) (fun p _ ↦ hl p)
      unfold PullsBack at hh
      rw [domain_trivial] at hh
      obtain ⟨a,ha⟩ := hh
      exact ⟨a,ha.trans (congrArg (Set.preimage f.hom.base) Set.image_univ)⟩

theorem towerCover_of_cuts {X : AdicSpace.{0}} (f : X ⟶ X) (hf : AdicSpace.IsFinite f)
    (hx : X.IsAnalytic) (h : ∀ b : AffineOpen X.obj, Cuts b.S.plus (PullsBack f b)) :
    TowerCover f.hom := by
  intro x
  obtain ⟨b,hb,_⟩ := finite_pair f hf x (hx.mem_analyticPoints x)
  exact ⟨b.U,hb,((affinePullback_iff_cuts f hf).mpr h).preimages b⟩

end ScottishTwentyFive.Eventual.Rigid
end
