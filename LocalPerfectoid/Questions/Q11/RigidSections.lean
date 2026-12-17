module

public import LocalPerfectoid.Questions.Q11.Refinement

/-! # Laurent fraction algebras as actual sections of the pasted sheaf

On every chart and every overlap, the algebra used in the analytic
scalar extension is canonically the ring of sections of the pasted
source. This identification commutes with restrictions.
-/

@[expose] public section
noncomputable section
namespace ScottishEleven.Analytic

open TauCeti AffinoidSubdomain StrongAdmissibleOpen CategoryTheory Opposite

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {d : ℕ} (C : ℕ → Chart K d) {D E : Chart K d}

local instance discAff : Fact (IsAffinoidAlgebra K (Disc K d)) := ⟨isAffinoidAlgebra_tate⟩

abbrev covered (D : Chart K d) : Prop := ∃ i, D.points ⊆ (C i).points

abbrev location (D : Chart K d) :=
  (strongToWeak (K := K) (A := Disc K d)).comapFunctor.obj D.domain

abbrev pulled := (strongToWeak (K := K) (A := Disc K d)).comapFunctor.op ⋙
  (traceFunctor C).op ⋙ (sourceSheaf C).obj

def sourceComparison : coordinates K (Disc K d) ⟶ pulled C :=
  fromCoordinates K _ ≫ Functor.whiskerLeft _ (analyticMap C)

abbrev Source (D : Chart K d) := (pulled C).obj (op D.domain)

theorem sourceComparison_bijective (hD : covered C D) :
    Function.Bijective ((sourceComparison C).app (op D.domain)) := by
  obtain ⟨i, hi⟩ := hD
  have h : location D ≤ chartFamily C i := by
    rw [location, GTopology.ContinuousMap.comapFunctor_obj, strongToWeak_comap,
      chartFamily, toStrongAdmissibleOpen_le_iff]
    apply SetLike.coe_subset_coe.mp
    simpa [Chart.domain, coe_ofMap] using hi
  exact (analytic_chart C i h).comp (bijective_fromCoordinates K _ _)

theorem chart_representation (D : Chart K d) :
    IsAffinoidSubdomainMap D.inclusion (D.domain : Set (MaximalSpectrum (Disc K d))) := by
  rw [Chart.domain, coe_ofMap]
  exact D.subdomain

/-- The explicit Laurent algebra is the full ring of analytic sections
of the glued source over the indicated subchart. -/
def chartSections (hD : covered C D) : D.Ring ≃+* Source C D :=
  (D.domain.sectionsAlgEquiv (chart_representation D)).symm.toRingEquiv.trans
    (RingEquiv.ofBijective ((sourceComparison C).app (op D.domain)).hom
      (sourceComparison_bijective C hD))

theorem domain_le (h : E.points ⊆ D.points) : E.domain ≤ D.domain := by
  apply SetLike.coe_subset_coe.mp
  simpa [Chart.domain, coe_ofMap] using h

def sourceRestriction (h : E.points ⊆ D.points) : Source C D →+* Source C E :=
  ((pulled C).map (homOfLE (domain_le h)).op).hom

theorem chartSections_natural (hD : covered C D) (hE : covered C E)
    (h : E.points ⊆ D.points) (φ : D.Ring →ₐ[K] E.Ring)
    (hφ : φ.comp D.inclusion = E.inclusion) (x : D.Ring) :
    sourceRestriction C h (chartSections C hD x) = chartSections C hE (φ x) := by
  let eD := D.domain.sectionsAlgEquiv (chart_representation D)
  let eE := E.domain.sectionsAlgEquiv (chart_representation E)
  have he : restrict (domain_le h) (eD.symm x) = eE.symm (φ x) := by
    apply eE.injective
    have h₀ := AlgHom.congr_fun (sectionsAlgEquiv_restrict (domain_le h)
      (chart_representation D) (chart_representation E) φ hφ) (eD.symm x)
    change eE (restrict _ _) = φ (eD (eD.symm x)) at h₀
    rwa [eD.apply_symm_apply, ← eE.apply_symm_apply (φ x)] at h₀
  have hn := ConcreteCategory.congr_hom
    ((sourceComparison C).naturality (homOfLE (domain_le h)).op) (eD.symm x)
  change ((sourceComparison C).app (op E.domain)) (restrict (domain_le h) (eD.symm x)) =
    sourceRestriction C h (chartSections C hD x) at hn
  rw [he] at hn
  exact hn.symm

variable (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
    [NormedAlgebra K L]

abbrev enlarged := fun i ↦ (C i).baseChange L

def sectionExtension (hD : covered C D)
    (hD' : covered (enlarged C L) (D.baseChange L)) :
    Source C D →+* Source (enlarged C L) (D.baseChange L) :=
  (chartSections _ hD').toRingHom.comp
    ((D.extend L).comp (chartSections _ hD).symm.toRingHom)

theorem sectionExtension_chartSections (hD : covered C D)
    (hD' : covered (enlarged C L) (D.baseChange L)) (x : D.Ring) :
    sectionExtension C L hD hD' (chartSections C hD x) =
      chartSections _ hD' (D.extend L x) := by
  simp [sectionExtension]

/-- All squares of actual restrictions commute with extension of scalars. -/
theorem sectionExtension_natural (hD : covered C D) (hE : covered C E)
    (hD' : covered (enlarged C L) (D.baseChange L))
    (hE' : covered (enlarged C L) (E.baseChange L))
    (h : E.points ⊆ D.points) (h' : (E.baseChange L).points ⊆ (D.baseChange L).points) :
    (sectionExtension C L hE hE').comp (sourceRestriction C h) =
    (sourceRestriction (enlarged C L) h').comp (sectionExtension C L hD hD') := by
  obtain ⟨φ, ψ, hφ, hψ, he⟩ := D.extend_restriction E L h h'
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := (chartSections C hD).surjective x
  rw [RingHom.comp_apply, RingHom.comp_apply, chartSections_natural C hD hE h φ hφ,
    sectionExtension_chartSections, sectionExtension_chartSections,
    chartSections_natural _ hD' hE' h' ψ hψ]
  exact congrArg (chartSections _ hE') (DFunLike.congr_fun he x)

end ScottishEleven.Analytic
end
