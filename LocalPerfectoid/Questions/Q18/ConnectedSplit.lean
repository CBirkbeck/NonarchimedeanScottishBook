module

public import LocalPerfectoid.Questions.Q18.LocalAbove
public import LocalPerfectoid.Questions.Q18.PullFull
public import LocalPerfectoid.Questions.Q18.EtaleSystem
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Connected
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-! # Splitting a finite étale algebra over a connected cover -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open AlgebraicGeometry TauCeti.FiniteEtaleScheme PreGaloisCategory
open scoped TensorProduct
variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of R))
    [ConnectedSpace (Spec (.of R))]

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

include x

omit [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R]
    [CompleteSpace R] [T2Space R] [IsStablyUniform R] in
theorem connected_extension (P : CommAlgCat.FiniteEtale.{0} R) [Module.FaithfullyFlat R P.obj] :
    ∃ (D : CommAlgCat.FiniteEtale.{0} R) (_ : P ⟶ D), ConnectedSpace (PrimeSpectrum D.obj) := by
  let E := finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of R)
  let X := (spec (.of R)).obj (op P)
  have hx : Nonempty X.obj.left := by
    unfold X
    rw [spec_obj_obj]
    change Nonempty (PrimeSpectrum P.obj)
    have : Nonempty (PrimeSpectrum R) := inferInstanceAs (Nonempty (Spec (.of R)))
    obtain ⟨p⟩ := this
    obtain ⟨q, -⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := P.obj) p
    exact ⟨q⟩
  have hu : Nonempty ((fiber x).obj X) := (not_initial_iff_fiber_nonempty _ _).mp fun a ↦
    (not_isEmpty_iff.mpr hx) ((FiniteEtaleScheme.isInitial_iff_isEmpty X).mp ⟨a⟩)
  obtain ⟨u⟩ := hu
  obtain ⟨B, r, -, _, _⟩ := exists_hom_from_galois_of_fiber (fiber x) X u
  let D := (E.inverse.obj B).unop
  let e : (spec (.of R)).obj (op D) ≅ B := by
    rw [← finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor]
    exact E.counitIso.app B
  have : (spec (.of R)).Full := by
    rw [← finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor]; infer_instance
  refine ⟨D, ((spec (.of R)).preimage (e.hom ≫ r)).unop, ?_⟩
  apply (isConnected_spec_obj_iff (.of R) D).mp
  apply (FiniteEtaleScheme.isConnected_iff_connectedSpace _).mpr
  exact e.hom.hom.left.homeomorph.connectedSpace_iff.mpr
    ((FiniteEtaleScheme.isConnected_iff_connectedSpace _).mp inferInstance)

theorem connected_standard (S : Pair R) (D : CommAlgCat.FiniteEtale.{0} R)
    [ConnectedSpace (PrimeSpectrum D.obj)] : ConnectedSpace (chart S D).X := by
  let T := (equivalence S).functor.obj (op D)
  let e : (spec (.of R)).obj (op D) ≅ (toScheme S).functor.obj T := by
    simp only [toScheme, Equivalence.trans_functor, Equivalence.symm_functor,
      finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor]
    exact (spec (.of R)).mapIso ((equivalence S).unitIso.app (op D))
  have : PreGaloisCategory.IsConnected ((spec (.of R)).obj (op D)) :=
    (isConnected_spec_obj_iff (.of R) D).mpr inferInstance
  let F := fiber x
  obtain ⟨a⟩ : Nonempty (F.obj ((spec (.of R)).obj (op D))) := inferInstance
  let t := F.map e.hom a
  apply transitive_connected S x T t
  intro y
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Aut F) a (F.map e.inv y)
  refine ⟨monodromy S x g, ?_⟩
  change g.asIso.hom.app ((toScheme S).functor.obj T) t = y
  apply (ConcreteCategory.bijective_of_isIso (F.map e.inv)).injective
  have he : F.map e.inv t = a := ConcreteCategory.congr_hom (F.mapIso e).hom_inv_id a
  exact ((ConcreteCategory.congr_hom (g.asIso.hom.naturality e.inv) t).symm).trans
    ((congrArg (fun z ↦ g.asIso.hom.app _ z) he).trans hg)

omit x in
theorem standard_surjective (S : Pair R) (D : CommAlgCat.FiniteEtale.{0} R)
    [ConnectedSpace (PrimeSpectrum D.obj)] : Function.Surjective
      (Affinoid.adic S D).hom.hom.base := by
  have : PreconnectedSpace (PrimeSpectrum R) := inferInstanceAs (PreconnectedSpace (Spec (.of R)))
  have hc : IsClopen (Set.range (PrimeSpectrum.comap (algebraMap R D.obj))) :=
    ⟨(PrimeSpectrum.isClosedMap_comap_of_isIntegral _
    (fun y ↦ Algebra.IsIntegral.isIntegral y)).isClosed_range,
      PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation.isOpen_range⟩
  have hf : Module.FaithfullyFlat R D.obj :=
    Module.FaithfullyFlat.of_comap_surjective
    (Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty _)))
  apply (Chart.finite_surjective (S := std S) (T := chart S D)
    (Pair.finiteAlgebra.isFiniteEtale_algebraHom S D.obj)).mpr
  rw [Pair.finiteAlgebra.algebraHom_toRingHom, RingHom.faithfullyFlat_algebraMap_iff]
  exact hf

theorem connected_split (S : Pair R) (Y : Type) [CommRing Y] [Algebra R Y]
    [Module.Finite R Y] [Algebra.Etale R Y] :
    ∃ (D : CommAlgCat.FiniteEtale.{0} R), ConnectedSpace (chart S D).X ∧
      Function.Surjective (Affinoid.adic S D).hom.hom.base ∧
      Algebra.IsFiniteSplit D.obj (D.obj ⊗[R] Y) := by
  obtain ⟨G, _, _, U, _, _, _, _, hU, h⟩ :=
    TauCeti.Algebra.exists_isFiniteEtaleTorsor_isTotallySplit R Y
  let P : CommAlgCat.FiniteEtale R := ⟨CommAlgCat.of R U, hU.finite, hU.etale⟩
  have : Module.FaithfullyFlat R P.obj := hU.faithfullyFlat
  obtain ⟨D, u, hD⟩ := connected_extension x P
  let _ := u.hom.hom.toRingHom.toAlgebra
  have : IsScalarTower R U D.obj := IsScalarTower.of_algebraMap_eq' u.hom.hom.comp_algebraMap.symm
  have hs : TauCeti.Algebra.IsTotallySplit D.obj (D.obj ⊗[R] Y) := h.tensorProduct_of_isScalarTower
  exact ⟨D, connected_standard x S D, standard_surjective S D, hs.isFiniteSplit⟩

end ScottishEighteen.Affinoid.Site
end
