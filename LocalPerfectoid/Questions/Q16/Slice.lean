module

public import LocalPerfectoid.Questions.Q16.ProObstruction

/-! # Closed restrictions of affinoid perfectoid probes

We retain the quotient map of rings and the closed embedding on points
when cutting an arbitrary test by a closed subset of a profinite chart.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Etale

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.AdicSpace TauCeti.Perfectoid
open CategoryTheory ScottishSixteen.ProfiniteChart

variable {p : ℕ} [Fact p.Prime]

theorem closed_kernel (X : Aff p) (D : Set ((underlying p).obj X)) :
    ∃ (Y : Aff p) (f : Y ⟶ X), D ⊆ Set.range ((underlying p).map f) ∧
      (∀ x ∈ Set.range ((underlying p).map f), ∀ a : X.R,
        (∀ z ∈ D, a ∈ (affPoints X z).val.supp) → a ∈ (affPoints X x).val.supp) ∧
      Function.Surjective (pullRing f) ∧ Topology.IsClosedEmbedding (onPoints f) := by
  let H : D → Ideal X.R := fun z ↦ (affPoints X z.val).val.supp
  let I := ⨅ z, H z
  have hr : I.IsRadical := Ideal.isRadical_iInf H (fun z ↦ Ideal.IsPrime.isRadical inferInstance)
  have hc : IsClosed (I : Set X.R) := by
    have h : (I : Set X.R) = ⋂ z, (H z : Set X.R) := by
      ext a
      exact Ideal.mem_iInf.trans Set.mem_iInter.symm
    rw [h]
    exact isClosed_iInter
      (fun z ↦ ((mem_spa_iff _ _).mp (affPoints X z.val).property).1.isClosed_supp)
  let : UniformSpace (X.R ⧸ I) := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup (X.R ⧸ I) := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace (X.R ⧸ I) := QuotientAddGroup.completeSpace_right X.R I.toAddSubgroup
  have hz : (p : X.R ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), X.zero, map_zero]
  have hperf : PerfectRing (X.R ⧸ I) p := by
    rcases subsingleton_or_nontrivial (X.R ⧸ I) with hs | hn
    · exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨y, Subsingleton.elim _ _⟩⟩
    have : CharP (X.R ⧸ I) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hz
    have : IsReduced (X.R ⧸ I) := (Ideal.isRadical_iff_quotient_reduced _).mp hr
    apply PerfectRing.ofSurjective
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨z, hz'⟩ := (perfect_of_zero X).bijective_frobenius.2 x
    exact ⟨Ideal.Quotient.mk I z, (map_pow (Ideal.Quotient.mk I) z p).symm.trans
      (congrArg (Ideal.Quotient.mk I) hz')⟩
  have hp : IsPerfectoidTateRing p (X.R ⧸ I) := by
    rcases subsingleton_or_nontrivial (X.R ⧸ I) with hs | hn
    · exact isPerfectoidTateRing_of_subsingleton p _
    have : CharP (X.R ⧸ I) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hz
    exact isPerfectoidTateRing_iff_perfectRing.mpr hperf
  have := isStablyUniform_of_perfectRing hz
  let B := X.integral.quotient I
  have hB := isSheafyForEveryPresentation_of_isStablyUniform B.isRingOfIntegralElements
  let Y : Aff p := { R := X.R ⧸ I, integral := B, zero := hz, sheafy := hB }
  let φ := X.integral.quotientHom I
  let f : Y ⟶ X := comapOfPair X.sheafy hB φ
  have he (z : spa B.plus) :
      (underlying p).map f ((affPoints Y).symm z) = (affPoints X).symm (φ.spaComap z) :=
    comapOfPair_base_ofPairHomeomorph_symm X.sheafy hB φ z
  refine ⟨Y, f, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hh : affPoints X x ∈ Set.range φ.spaComap := by
      rw [Pair.Hom.range_spaComap_quotientHom]
      exact iInf_le H (⟨x, hx⟩ : D)
    obtain ⟨z, hz'⟩ := hh
    exact ⟨_, (he z).trans ((congrArg (affPoints X).symm hz').trans
      ((affPoints X).symm_apply_apply x))⟩
  · rintro _ ⟨z, rfl⟩ a ha
    obtain ⟨z, rfl⟩ := (affPoints Y).symm.surjective z
    rw [he, Homeomorph.apply_symm_apply]
    have hh : φ.spaComap z ∈ Set.range φ.spaComap := ⟨z, rfl⟩
    rw [Pair.Hom.range_spaComap_quotientHom] at hh
    exact (show I ≤ (φ.spaComap z).val.supp from hh)
      (Ideal.mem_iInf.mpr (fun x ↦ ha _ x.property))

  · unfold pullRing
    erw [ofPairHomEquiv_comapOfPair, Pair.Hom.toRingHom_quotientHom]
    exact Ideal.Quotient.mk_surjective
  · have hf : onPoints f = (affPoints X).symm ∘ φ.spaComap ∘ affPoints Y := by
      funext y
      have h := he (affPoints Y y)
      rw [Homeomorph.symm_apply_apply] at h
      exact h
    rw [hf]
    exact (affPoints X).symm.isClosedEmbedding.comp
      ((Pair.Hom.isClosedEmbedding_spaComap_quotientHom _ I).comp (affPoints Y).isClosedEmbedding)

variable (p) (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [CharP F p] [IsPerfectoidField p F]
    {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T]

theorem closed_slice {X : Aff p} (g : X ⟶ profinite p F T) {U : Set T} (hu : IsClosed U) :
    ∃ (Y : Aff p) (f : Y ⟶ X), Set.range ((underlying p).map f) = coord p F g ⁻¹' U ∧
      Function.Surjective (pullRing f) ∧ Topology.IsClosedEmbedding (onPoints f) := by
  obtain ⟨Y, f, hs, hh, hg⟩ := closed_kernel X (coord p F g ⁻¹' U)
  refine ⟨Y, f, Set.Subset.antisymm ?_ hs, hg⟩
  intro x hx
  change coord p F g x ∈ U
  by_contra h
  obtain ⟨V, hv, hm, hn⟩ := exists_isClopen_mem_of_isOpen hu.isOpen_compl
    (show coord p F g x ∈ Uᶜ from h)
  let φ := ofPairHomEquiv (sheafy F p T) X.sheafy g
  have hφ (z : (underlying p).obj X) :
      φ.spaComap (affPoints X z) = point (coord p F g z) := by
    have he := comapOfPair_base_ofPairHomeomorph_symm (sheafy F p T) X.sheafy φ (affPoints X z)
    dsimp only [φ, affPoints] at he
    erw [comapOfPair_ofPairHomEquiv, Homeomorph.symm_apply_apply] at he
    apply (ofPairHomeomorph _ (sheafy F p T)).symm.injective
    erw [← he]
    exact ((points F p T).apply_symm_apply _).symm
  have eq (z : (underlying p).obj X) :
      φ.toRingHom (chi F hv) ∈ (affPoints X z).val.supp ↔ coord p F g z ∉ V := by
    have e : chi F hv ∈ (φ.spaComap (affPoints X z)).val.supp ↔ coord p F g z ∉ V := by
      rw [hφ, point_mem_supp, chi_apply]
      split <;> simp_all only [one_ne_zero, not_true_eq_false, not_false_eq_true]
    rw [Pair.Hom.spaComap_val, supp_comap, Ideal.mem_comap] at e
    exact e
  exact (eq x).mp (hh x hx _ (fun z hz ↦ (eq z).mpr fun hm' ↦ hn hm' hz)) hm

end ScottishSixteen.Support.Perf.Etale
end
