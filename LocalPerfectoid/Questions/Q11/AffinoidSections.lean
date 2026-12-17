module

public import LocalPerfectoid.Questions.Q11.AnalyticSheaf
public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Separated

/-! # Original analytic functions survive the comparison
Finite affinoid descent gives uniqueness on the weak site, hence
injectivity into the extension on the strong site and into a pasted chart.
-/

@[expose] public section
noncomputable section

namespace ScottishEleven.Analytic
open TauCeti CategoryTheory Opposite AffinoidSubdomain StrongAdmissibleOpen

variable (K A : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [Algebra K A] [Fact (IsAffinoidAlgebra K A)]

theorem separated : Presieve.IsSeparated (weak K A) (coordinates K A ⋙ forget CommRingCat) := by
  intro V R hR
  obtain ⟨S, hf, he, hsub⟩ := mem_weakGTopology_grothendieckTopology_iff.mp hR
  have hm := (weakGTopology_covers_iff_of_finite hf).mpr he
  have hs := (weakGTopology_covers_iff.mp hm).1
  let : Finite S := hf
  refine isSeparatedFor_of_finite_cover (fun W : S ↦ W.val) (fun W ↦ hs W.val W.property)
    ?_ R.arrows (fun W ↦ hsub W.val (homOfLE (hs W.val W.property))
      ((GTopology.coverPresieve_apply _ _).mpr W.property))
  intro x hx
  have h : x ∈ ⋃₀ ((fun W : AffinoidSubdomain K A ↦ (W : Set (MaximalSpectrum A))) '' S) :=
    he.symm ▸ hx
  obtain ⟨_, ⟨W, hw, rfl⟩, hxw⟩ := h
  exact ⟨⟨W, hw⟩, hxw⟩

/-- Each original coordinate ring embeds into the ring on the corresponding
strong open, including nilpotent functions. -/
theorem injective_fromCoordinates (V : AffinoidSubdomain K A) :
    Function.Injective ((fromCoordinates K A).app (op V)) := by
  have hi := (Presheaf.isLocallyInjective_iff_injective_of_separated (weak K A)
    (toSheafify (weak K A) (coordinates K A)) (separated K A)).mp inferInstance (op V)
  intro x y h
  apply hi
  change (restrictIso K A).hom.app (op V) ((toSheafify (weak K A) (coordinates K A)).app (op V) x) =
    (restrictIso K A).hom.app (op V) ((toSheafify (weak K A) (coordinates K A)).app (op V) y) at h
  exact (ConcreteCategory.bijective_of_isIso ((restrictIso K A).hom.app (op V))).injective h

/-- Every section on an affinoid is given on a finite affinoid cover by
unique elements of the original coordinate rings. -/
theorem finite_representatives (V : AffinoidSubdomain K A)
    (s : ((strongToWeak (K := K) (A := A)).comapFunctor.op ⋙ (analytic K A).obj).obj (op V)) :
    ∃ S : Set (AffinoidSubdomain K A), S.Finite ∧ weakGTopology.Covers V S ∧
      ∀ W ∈ S, ∃ h : W ≤ V, ∃! t : (coordinates K A).obj (op W),
        (fromCoordinates K A).app (op W) t =
          ((strongToWeak (K := K) (A := A)).comapFunctor.op ⋙ (analytic K A).obj).map
            (homOfLE h).op s := by
  have hl : Presheaf.IsLocallySurjective (weak K A) (fromCoordinates K A) := by
    unfold fromCoordinates
    infer_instance
  obtain ⟨S, hf, he, hsub⟩ := mem_weakGTopology_grothendieckTopology_iff.mp
    (Presheaf.imageSieve_mem (weak K A) (fromCoordinates K A) (U := op V) s)
  have hm := (weakGTopology_covers_iff_of_finite hf).mpr he
  refine ⟨S, hf, hm, ?_⟩
  intro W hw
  have h := (weakGTopology_covers_iff.mp hm).1 W hw
  obtain ⟨t, ht⟩ := hsub W (homOfLE h) ((GTopology.coverPresieve_apply _ _).mpr hw)
  exact ⟨h, t, ht, fun y hy ↦ injective_fromCoordinates K A W (hy.trans ht.symm)⟩

end ScottishEleven.Analytic
end
