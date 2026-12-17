module

public import LocalPerfectoid.Questions.Q11.PastedSheaf
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-! # The associated sheaf of the classical affinoid coordinate algebras

Start on the weak site with Tau Ceti's affinoid subdomains and actual
restriction maps. Take the associated sheaf of commutative rings and
extend to the strong site by the equivalence for the dense subsite.
-/

@[expose] public section
noncomputable section

namespace ScottishEleven.Analytic
open TauCeti CategoryTheory Opposite
open AffinoidSubdomain StrongAdmissibleOpen

variable (K A : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CommRing A] [Algebra K A]

def coordinates : (AffinoidSubdomain K A)ᵒᵖ ⥤ CommRingCat.{0} :=
  AffinoidSubdomain.presheaf ⋙ forget₂ (CommAlgCat K) CommRingCat

variable [Fact (IsAffinoidAlgebra K A)]

abbrev weak := (weakGTopology (K := K) (A := A)).grothendieckTopology
abbrev strong := (strongGTopology (K := K) (A := A)).grothendieckTopology

def associated : Sheaf (weak K A) CommRingCat.{0} :=
  (presheafToSheaf (weak K A) CommRingCat).obj (coordinates K A)

def analytic : Sheaf (strong K A) CommRingCat.{0} :=
  (sheafEquivWeakStrong CommRingCat).functor.obj (associated K A)

theorem analytic_isSheaf : Presieve.IsSheaf (strong K A)
    ((analytic K A).obj ⋙ forget CommRingCat) :=
  (isSheaf_iff_isSheaf_of_type _ _).mp
    ((Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)).mp (analytic K A).property)

/-- Restricting the strong extension recovers the associated sheaf, naturally
in the affinoid subdomain. -/
def restrictIso : sheafify (weak K A) (coordinates K A) ≅
    (strongToWeak (K := K) (A := A)).comapFunctor.op ⋙
    (analytic K A).obj := by
  let e := sheafEquivWeakStrong (K := K) (A := A) CommRingCat.{0}
  have h := e.unitIso.app (associated K A)
  change associated K A ≅ (sheafEquivWeakStrong CommRingCat).inverse.obj (analytic K A) at h
  rw [sheafEquivWeakStrong_inverse] at h
  exact (sheafToPresheaf (weak K A) CommRingCat).mapIso h

def fromCoordinates : coordinates K A ⟶ (strongToWeak (K := K) (A := A)).comapFunctor.op ⋙
    (analytic K A).obj :=
  toSheafify (weak K A) (coordinates K A) ≫ (restrictIso K A).hom

theorem isIso_of_isSheaf (h : Presheaf.IsSheaf (weak K A) (coordinates K A)) :
    IsIso (fromCoordinates K A) := by
  let := isIso_toSheafify (weak K A) h
  unfold fromCoordinates
  infer_instance

end ScottishEleven.Analytic

namespace ScottishEleven
open CategoryTheory Opposite TauCeti Pasting StrongAdmissibleOpen Analytic

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {d : ℕ}

local instance discAff : Fact (IsAffinoidAlgebra K (Disc K d)) := ⟨isAffinoidAlgebra_tate⟩

def chartFamily (C : ℕ → Chart K d) (i : ℕ) := (C i).domain.toStrongAdmissibleOpen

/-- The pasted source carries the associated analytic sheaf, including when
the whole family does not give an admissible open of the target. -/
def sourceSheaf (C : ℕ → Chart K d) :
    Sheaf (glued strongGTopology (chartFamily C) saturated_strongGTopology).grothendieckTopology
      CommRingCat.{0} :=
  ⟨pastedRings strongGTopology (chartFamily C) (analytic K (Disc K d)).obj,
    (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)).mpr
      ((isSheaf_iff_isSheaf_of_type _ _).mpr
        (pasted_isSheaf strongGTopology (chartFamily C) saturated_strongGTopology _
          (analytic_isSheaf K (Disc K d))))⟩

def pullAnalytic (C : ℕ → Chart K d) (V : StrongAdmissibleOpen K (Disc K d)) :
    (analytic K (Disc K d)).obj.obj (op V) →+*
      (sourceSheaf C).obj.obj (op (traceOpen strongGTopology (chartFamily C) V)) :=
  pullSections strongGTopology (chartFamily C) (analytic K (Disc K d)).obj V

def traceFunctor (C : ℕ → Chart K d) : StrongAdmissibleOpen K (Disc K d) ⥤
    Pasting.Opens strongGTopology (chartFamily C) where
  obj := traceOpen strongGTopology (chartFamily C)
  map f := homOfLE (Set.preimage_mono (StrongAdmissibleOpen.setEmbedding.monotone (leOfHom f)))

def traceFunctorIso (C : ℕ → Chart K d) :
    traceFunctor C ≅ (gluedInclusion C).comapFunctor :=
  NatIso.ofComponents (fun V ↦ eqToIso (by
    rw [GTopology.ContinuousMap.comapFunctor_obj]
    rfl)) (by intros; exact Subsingleton.elim _ _)

/-- A morphism of ring presheaves over the actual inclusion. -/
def analyticMap (C : ℕ → Chart K d) : (analytic K (Disc K d)).obj ⟶
    (traceFunctor C).op ⋙ (sourceSheaf C).obj where
  app V := CommRingCat.ofHom (pullAnalytic C V.unop)
  naturality V W f := by
    ext x
    exact (pull_natural strongGTopology (chartFamily C) (analytic K (Disc K d)).obj
      (leOfHom f.unop) x).symm

theorem analytic_chart (C : ℕ → Chart K d) (i : ℕ)
    {V : StrongAdmissibleOpen K (Disc K d)} (h : V ≤ chartFamily C i) :
    Function.Bijective (pullAnalytic C V) :=
  local_bijective strongGTopology (chartFamily C) saturated_strongGTopology _
    (analytic_isSheaf K (Disc K d)) h

/-- Open embedding of the pasted G-space, with the given map of sheaves
an isomorphism over all admissible opens in the image. -/
def AnalyticOpenEmbedding (C : ℕ → Chart K d) : Prop :=
  OpenEmbedding (gluedInclusion C) ∧
    ∃ V : StrongAdmissibleOpen K (Disc K d),
      (Set.range (gluedInclusion C)) = (V : Set _) ∧
      ∀ W ≤ V, Function.Bijective (pullAnalytic C W)

theorem analyticOpenEmbedding_iff (C : ℕ → Chart K d) :
    AnalyticOpenEmbedding C ↔ OpenEmbedding (gluedInclusion C) := by
  refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
  obtain ⟨_, V, hV, hbij⟩ := (ringed_embedding_iff strongGTopology (chartFamily C)
    saturated_strongGTopology _ (analytic_isSheaf K (Disc K d))).mp h
  refine ⟨V, ?_, hbij⟩
  rw [← StrongAdmissibleOpen.setEmbedding_apply V]
  refine Eq.trans ?_ (Pasting.union_eq strongGTopology (chartFamily C) hV)
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The same scalar extension diagram works for the associated analytic
sheaves. The source sheaves on both sides are constructed by sourceSheaf. -/
theorem problem11_analytic :
    ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
      (L : Type) (_ : NontriviallyNormedField L) (_ : IsUltrametricDist L) (_ : CompleteSpace L)
      (_ : NormedAlgebra K L) (C : ℕ → Chart K 2),
      SeparatedDisc K 2 ∧ Separated C ∧ AnalyticOpenEmbedding C ∧ ScalarExtension C L ∧
      SeparatedDisc L 2 ∧ Separated (fun n ↦ (C n).baseChange L) ∧
      ¬ AnalyticOpenEmbedding (fun n ↦ (C n).baseChange L) := by
  obtain ⟨K, _, _, _, L, _, _, _, _, C, hK, hC, ho, hb, hL, hs, hn⟩ := problem11_paste
  exact ⟨K, inferInstance, inferInstance, inferInstance, L, inferInstance, inferInstance,
    inferInstance, inferInstance, C, hK, hC, (analyticOpenEmbedding_iff C).mpr ho,
    hb, hL, hs, fun h ↦ hn ((analyticOpenEmbedding_iff _).mp h)⟩

end ScottishEleven
end
