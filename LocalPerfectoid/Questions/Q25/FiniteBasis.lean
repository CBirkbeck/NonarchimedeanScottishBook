module
public import LocalPerfectoid.Questions.Q25.AnalyticFinite
public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Finite.Basic

/-! # Finite Tate charts form a basis on the analytic locus -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace CompleteAffinoidOpen

set_option maxHeartbeats 2400000

variable {X Y : PreAdicSpace.{0}}

private def huber_chart (a : AffineOpen Y) : CompleteAffinoidOpen Y where
  Ring := a.B
  pair := a.S
  pairOfDefinition := a.Q
  le_plus := a.hQ
  isSheaf := a.hS.isSheaf a.Q a.hQ
  hom := a.j
  isOpenImmersion := a.hj

/-- Finiteness on a Tate chart persists over its rational subdomains. -/
theorem FiniteOn.rational {f : X ⟶ Y} {a : AffineOpen Y} (h : FiniteOn f a)
    (T : Finset a.B) (s : a.B) (ht : IsOpen (Ideal.span (T : Set a.B) : Set a.B)) :
    ∃ u : AffineOpen Y,
      Set.range u.j.base = a.j.base '' (spaBasicOpen a.S.plus T s : Set (spa a.S.plus)) ∧
      FiniteOn f u := by
  obtain ⟨b,g,hr,hc,hf⟩ := h
  refine finite_restrict f (huber_chart a) (huber_chart b) (a.pull b g) hf ?_ hr.ge T s ht
    (.inr ⟨a.tate,b.tate⟩)
  dsimp only [huber_chart,pairComap,AffineOpen.pull]
  rw [presentationLimitPreAdicSpacePairComap_presentationLimitHomPairHom]
  exact hc

/-- Shrinking a finite Huber chart around an analytic point gives a
finite Tate chart, including the entire inverse image of the target chart. -/
theorem finite_on_analytic {X Y : AdicSpace.{0}} (f : X ⟶ Y) (hf : AdicSpace.IsFinite f)
    (y : Y.obj) (hy : y ∈ Y.obj.analyticPoints) :
    ∃ a : AffineOpen Y.obj, y ∈ a.U ∧ FiniteOn f.hom a := by
  classical
  obtain ⟨V, hyV, A, _, _, _, _, _, _, _, S, P, hP, B, _, _, _, _, _, _, _, T, Q, hQ, φ, hφ,
    hs, eV, eU, hfac⟩ :=
    (AdicSpace.targetLocally_iff f).mp ((AdicSpace.isFinite_iff f).mp hf) y
  let y' : Y.obj.restrict V.isOpenEmbedding := ⟨y,hyV⟩
  have hy' : y' ∈ (Y.obj.restrict V.isOpenEmbedding).analyticPoints := by
    rw [analyticPoints_restrict]
    exact hy
  obtain ⟨G, hG⟩ := P.fg_idealOfDefinition
  have hz : (eV.hom.base y' : spa S.plus).val ∈ spaAnalytic S.plus := by
    have h := mapsTo_analyticPoints_of_isOpenImmersion eV.hom hy'
    rw [analyticPoints_presentationLimitPreAdicSpace] at h
    exact h
  rw [spaAnalytic_eq_biUnion_rationalSubset P S.plus G hG] at hz
  obtain ⟨g,hg,hyg⟩ := Set.mem_iUnion₂.mp hz
  let t : Finset A := G.image (↑)
  have ht : IsOpen (Ideal.span (t : Set A) : Set A) := by
    unfold t
    rw [P.span_image_eq_extendedIdealOfDefinition G hG]
    exact P.isOpen_extendedIdealOfDefinition
  have hs' : IsTopologicallyNilpotent (g : A) :=
    P.isTopologicallyNilpotent_of_mem_idealOfDefinition
      (hG ▸ Ideal.subset_span (Finset.mem_coe.mpr hg))
  let hS := AdicSpace.isSheaf_of_restrict_iso P hP eV
  let a := ofRestrictIso S P hP hS eV
  let b := ofRestrictIso T Q hQ hs eU
  have hc : a.pairComap b φ ≫ a.hom = b.hom ≫ f.hom :=
    ofRestrictIso_pairComap_comp_hom S P hP hS eV T Q hQ hs eU φ hfac
  have hr : f.hom.base ⁻¹' Set.range a.hom.base ⊆ Set.range b.hom.base := by
    rintro x ⟨z,hz⟩
    have hx : x ∈ (Opens.map f.hom.base).obj V := by
      change f.hom.base x ∈ V
      rw [←hz]
      exact (eV.inv.base z).property
    exact ⟨_,ofRestrictIso_hom_base T Q hQ hs eU hx⟩
  obtain ⟨u,hu,hf'⟩ := finite_restrict f.hom a b φ hφ hc hr t (g : A) ht (.inl hs')
  refine ⟨u,?_,hf'⟩
  change y ∈ Set.range u.j.base
  rw [hu]
  exact ⟨eV.hom.base y',mem_spaBasicOpen.mpr hyg,ofRestrictIso_hom_base S P hP hS eV hyV⟩

/-- The actual target-local finiteness condition in Tau Ceti gives a
basis on the analytic locus of finite maps of complete sheafy Tate pairs. -/
theorem finite_on_basis {X Y : AdicSpace.{0}} (f : X ⟶ Y) (hf : AdicSpace.IsFinite f)
    (y : Y.obj) (hy : y ∈ Y.obj.analyticPoints) (V : Opens Y.obj) (hV : y ∈ V) :
    ∃ d : AffineOpen Y.obj, y ∈ d.U ∧ d.U ≤ V ∧ FiniteOn f.hom d := by
  obtain ⟨b,⟨z,rfl⟩,hb⟩ := finite_on_analytic f hf y hy
  obtain ⟨p,hp,hz,hle⟩ := exists_presentation_mem_spaBasicOpen_le b.Q
    (show z ∈ (Opens.map b.j.base).obj V from hV)
  obtain ⟨d,hd,hf'⟩ := hb.rational p.num p.den hp
  refine ⟨d,?_,?_,hf'⟩
  · change b.j.base z ∈ Set.range d.j.base
    rw [hd]
    exact Set.mem_image_of_mem b.j.base hz
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := hd ▸ show x ∈ Set.range d.j.base from hx
    exact hle hu

end ScottishTwentyFive.Eventual.Rigid
end
