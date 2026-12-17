module

public import LocalPerfectoid.Questions.Q11.Refinement

/-! # The big site of strict affinoids

We use the sheaf definition of rigid spaces. The test category consists of
all strict affinoid algebras with all algebra homomorphisms. A basis for
the coverings is given by finite covers by affinoid subdomains.
Tate gluing proves that every affinoid represents a sheaf.
-/

@[expose] public section
noncomputable section
namespace ScottishEleven.Rigid

open TauCeti AffinoidSubdomain CategoryTheory

structure Aff (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] where
  carrier : Type
  [ring : CommRing carrier]
  [alg : Algebra K carrier]
  aff : IsAffinoidAlgebra K carrier

attribute [instance] Aff.ring Aff.alg

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

instance : CoeSort (Aff K) Type := ⟨Aff.carrier⟩
instance (A : Aff K) : Fact (IsAffinoidAlgebra K A) := ⟨A.aff⟩

instance : Category.{0} (Aff K) where
  Hom A B := A →ₐ[K] B
  id A := AlgHom.id K A
  comp f g := AlgHom.comp g f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

namespace Aff

def of {A : Type} [CommRing A] [Algebra K A] (h : IsAffinoidAlgebra K A) : Aff K :=
  ⟨A, h⟩

variable {A : Aff K} {V W : AffinoidSubdomain K A}

abbrev piece (V : AffinoidSubdomain K A) : Aff K := of V.isAffinoidAlgebra
abbrev res (h : V ≤ W) : piece W ⟶ piece V := restrict h
abbrev toPiece (V : AffinoidSubdomain K A) : A ⟶ piece V := V.toSections

def points (A : Aff K) : Aff K ⥤ Type where
  obj B := A →ₐ[K] B
  map f := TypeCat.ofHom fun φ ↦ AlgHom.comp f φ
  map_id _ := rfl
  map_comp _ _ := rfl

end Aff

open Aff

/-- The sheaf condition on a basis of coverings of the large rigid site. -/
def AffinoidSheaf (F : Aff K ⥤ Type) : Prop :=
  ∀ (A : Aff K) {I : Type} [Finite I] (W : I → AffinoidSubdomain K A),
    (∀ x, ∃ i, x ∈ W i) → ∀ (s : ∀ i, F.obj (piece (W i))),
      (∀ i j (Z : AffinoidSubdomain K A) (hi : Z ≤ W i) (hj : Z ≤ W j),
        F.map (res hi) (s i) = F.map (res hj) (s j)) →
          ∃! a : F.obj A, ∀ i, F.map (toPiece (W i)) a = s i

variable {A B : Aff K} {I : Type} [Finite I] (W : I → AffinoidSubdomain K B)
  (hc : ∀ x, ∃ i, x ∈ W i)

include hc in
theorem ring_glue (s : ∀ i, (W i).sections)
    (hs : ∀ i j (Z : AffinoidSubdomain K B) (hi : Z ≤ W i) (hj : Z ≤ W j),
      restrict hi (s i) = restrict hj (s j)) :
    ∃! a : B, ∀ i, (W i).toSections a = s i := by
  obtain ⟨a, ha, hu⟩ := Analytic.tate_gluing (V := ⊤) W (fun _ ↦ le_top)
    (fun x _ ↦ hc x) s hs
  have idtop : IsAffinoidSubdomainMap (AlgHom.id K B)
      ((⊤ : AffinoidSubdomain K B) : Set (MaximalSpectrum B)) := by
    rw [coe_top]
    exact IsAffinoidSubdomainMap.id B.aff
  let e := (⊤ : AffinoidSubdomain K B).sectionsAlgEquiv idtop
  refine ⟨e a, fun i ↦ ?_, fun b hb ↦ ?_⟩
  · have h₀ : (⊤ : AffinoidSubdomain K B).toSections (e a) = a :=
      e.injective (sectionsAlgEquiv_toSections _ _ _)
    rw [← restrict_toSections (show W i ≤ ⊤ from le_top), h₀]
    exact ha i
  · have h₀ := hu ((⊤ : AffinoidSubdomain K B).toSections b)
      (fun i ↦ (restrict_toSections _ _).trans (hb i))
    rw [← h₀]
    exact (sectionsAlgEquiv_toSections ⊤ idtop b).symm

include hc in
theorem ring_ext {x y : B} (h : ∀ i, (W i).toSections x = (W i).toSections y) : x = y :=
  (ring_glue W hc (fun i ↦ (W i).toSections y) (fun i j Z hi hj ↦ by
    rw [restrict_toSections, restrict_toSections])).unique h (fun i ↦ rfl)

include hc in
theorem hom_glue (s : ∀ i, A →ₐ[K] (W i).sections)
    (hs : ∀ i j (Z : AffinoidSubdomain K B) (hi : Z ≤ W i) (hj : Z ≤ W j),
      (restrict hi).comp (s i) = (restrict hj).comp (s j)) :
    ∃! a : A →ₐ[K] B, ∀ i, (W i).toSections.comp a = s i := by
  have h (x : A) := (ring_glue W hc (fun i ↦ s i x)
    (fun i j Z hi hj ↦ AlgHom.congr_fun (hs i j Z hi hj) x)).exists
  choose g hg using h
  let a : A →ₐ[K] B := {
    toFun := g
    map_one' := ring_ext W hc (fun i ↦ by rw [hg, map_one, map_one])
    map_mul' := fun x y ↦ ring_ext W hc (fun i ↦ by rw [hg, map_mul, map_mul, hg, hg])
    map_zero' := ring_ext W hc (fun i ↦ by rw [hg, map_zero, map_zero])
    map_add' := fun x y ↦ ring_ext W hc (fun i ↦ by rw [hg, map_add, map_add, hg, hg])
    commutes' := fun c ↦ ring_ext W hc (fun i ↦ by rw [hg, AlgHom.commutes, AlgHom.commutes]) }
  refine ⟨a, fun i ↦ AlgHom.ext fun x ↦ hg x i, fun b hb ↦ AlgHom.ext fun x ↦ ?_⟩
  exact ring_ext W hc (fun i ↦ (AlgHom.congr_fun (hb i) x).trans (hg x i).symm)

theorem points_isSheaf (A : Aff K) : AffinoidSheaf (points A) :=
  fun _ _ _ W hc s hs ↦ hom_glue (A := A) W hc s hs

end ScottishEleven.Rigid
end
