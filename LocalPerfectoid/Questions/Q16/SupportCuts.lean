module

public import LocalPerfectoid.Questions.Q16.ClosedFactor
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair

/-! # Affinoid perfectoid cuts for closed profinite chart images

For a family of valuations on an affinoid test, intersect their supports
and take the quotient. In characteristic p this is perfectoid. For the
inverse image of a closed profinite subset, clopen characteristic
functions guarantee that taking this quotient adds no points.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.AdicSpace TauCeti.Perfectoid
open CategoryTheory ScottishSixteen.ProfiniteChart

variable {p : ℕ} [Fact p.Prime]

abbrev affPoints (X : Aff p) := ofPairHomeomorph X.integral X.sheafy

theorem perfect_of_zero (X : Aff p) : PerfectRing X.R p := by
  rcases subsingleton_or_nontrivial X.R with hs | hn
  · exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨y, Subsingleton.elim _ _⟩⟩
  · have : CharP X.R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr X.zero
    exact isPerfectoidTateRing_iff_perfectRing.mp X.perf

theorem support_kernel (X : Aff p) (D : Set ((underlying p).obj X)) :
    ∃ (Y : Aff p) (f : Y ⟶ X), D ⊆ Set.range ((underlying p).map f) ∧
      (∀ x ∈ Set.range ((underlying p).map f), ∀ a : X.R,
        (∀ z ∈ D, a ∈ (affPoints X z).val.supp) → a ∈ (affPoints X x).val.supp) ∧
      ∀ a : X.R, (∀ z ∈ D, a ∈ (affPoints X z).val.supp) →
        (ofPairHomEquiv X.sheafy Y.sheafy f).toRingHom a = 0 := by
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
  refine ⟨Y, f, ?_, ?_, ?_⟩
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

  · intro a ha
    change (ofPairHomEquiv X.sheafy hB (comapOfPair X.sheafy hB φ)).toRingHom a = 0
    rw [ofPairHomEquiv_comapOfPair, Pair.Hom.toRingHom_quotientHom, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_iInf.mpr (fun x ↦ ha _ x.property)

theorem support_cut (X : Aff p) (D : Set ((underlying p).obj X)) :
    ∃ (Y : Aff p) (f : Y ⟶ X), D ⊆ Set.range ((underlying p).map f) ∧
      ∀ x ∈ Set.range ((underlying p).map f), ∀ a : X.R,
        (∀ z ∈ D, a ∈ (affPoints X z).val.supp) → a ∈ (affPoints X x).val.supp := by
  obtain ⟨Y, f, h₁, h₂, _⟩ := support_kernel X D
  exact ⟨Y, f, h₁, h₂⟩

variable (p) (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [CharP F p] [IsPerfectoidField p F]
    {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T]

def embed {S : Type} [TopologicalSpace S] [CompactSpace S] (i : C(S, T)) :
    profinite p F S ⟶ profinite p F T := ProfiniteChart.map F p i

abbrev coord {X : Aff p} (g : X ⟶ profinite p F T) (x : (underlying p).obj X) :=
  (points F p T).symm ((underlying p).map g x)

theorem closed_cut {X : Aff p} (g : X ⟶ profinite p F T) {U : Set T} (hu : IsClosed U) :
    ∃ (Y : Aff p) (f : Y ⟶ X), Set.range ((underlying p).map f) = coord p F g ⁻¹' U := by
  obtain ⟨Y, f, hs, hh⟩ := support_cut X (coord p F g ⁻¹' U)
  refine ⟨Y, f, Set.Subset.antisymm ?_ hs⟩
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

theorem cover {ι : Type} [Finite ι] (S : ι → Type)
    [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]
    (u : ∀ i, C(S i, T)) (hu : ∀ i, Function.Injective (u i))
    (hs : ∀ t, ∃ i, t ∈ Set.range (u i)) :
    Sieve.ofArrows _ (fun i ↦ embed p F (u i)) ∈ vTopology p (profinite p F T) := by
  intro X g
  choose Y f hf using fun i ↦ closed_cut p F g (isCompact_range (u i).continuous).isClosed
  refine ⟨ι, inferInstance, Y, f, ?_, ?_⟩
  · intro i
    have h (z) : coord p F (f i ≫ g) z ∈ Set.range (u i) := by
      have : (underlying p).map (f i) z ∈ Set.range ((underlying p).map (f i)) := ⟨z, rfl⟩
      rwa [hf] at this
    obtain ⟨k, hk, _⟩ := closed_factor F p (u i) (hu i) (P := (Y i).integral)
      (hP := (Y i).sheafy) (f i ≫ g) h
    exact ⟨_, k, embed p F (u i), Presieve.ofArrows.mk i, hk⟩
  · intro x
    obtain ⟨i, hi⟩ := hs (coord p F g x)
    exact ⟨i, show x ∈ Set.range ((underlying p).map (f i)) by rwa [hf]⟩

end ScottishSixteen.Support.Perf
end
