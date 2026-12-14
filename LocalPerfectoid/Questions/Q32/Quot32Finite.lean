module

public import LocalPerfectoid.Questions.Q32.NilResults
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import TauCeti.Topology.Algebra.Ring.Ideal

/-!
# Finite coefficient algebras

The reduced quotient of a finite algebra over a perfect infinite field
has a single generator. Use finite étale splitting over an algebraic closure
and avoid the finitely many subspaces where two embeddings agree.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.ScottishBook.Quot32
open TensorProduct TauCeti.Huber Module

section Algebra
variable (K R : Type) [Field K] [CommRing R] [Algebra K R] [Module.Finite K R]

attribute [local instance] Ideal.Quotient.field in
theorem etale_of_reduced [PerfectField K] [IsReduced R] : Algebra.FormallyEtale K R := by
  have : IsArtinianRing R := .of_finite K R
  rw [Algebra.FormallyEtale.iff_of_equiv ((IsArtinianRing.equivPi R).restrictScalars K),
    Algebra.FormallyEtale.pi_iff]
  intro m
  exact Algebra.FormallyEtale.of_isSeparable K _

theorem many_embeddings (L : Type) [Field L] [Algebra K L] [IsSepClosed L]
    [Algebra.FormallyEtale K R] :
    finrank K R ≤ Nat.card (R →ₐ[K] L) := by
  classical
  let I := PrimeSpectrum (L ⊗[K] R)
  have : IsArtinianRing (L ⊗[K] R) := .of_finite L _
  let _ : Fintype I := Fintype.ofFinite _
  let E := Algebra.FormallyEtale.equivPiOfIsSepClosed L (L ⊗[K] R)
  let g (i : I) := (Pi.evalAlgHom L (fun _ : I => L) i).comp E.toAlgHom
  let f (i : I) := ((g i).restrictScalars K).comp Algebra.TensorProduct.includeRight
  have hf : Function.Injective f := by
    intro i j e
    have h : g i = g j := by
      apply Algebra.TensorProduct.ext
      · apply Subsingleton.elim
      · exact e
    have h' := DFunLike.congr_fun h (E.symm (Pi.single i 1))
    change E (E.symm _) i = E (E.symm _) j at h'
    by_contra hne
    simp [Pi.single_eq_of_ne (Ne.symm hne)] at h'
  have he : finrank K R = Nat.card I := by
    rw [← finrank_baseChange (R := L), E.toLinearEquiv.finrank_eq, finrank_pi, Nat.card_eq_fintype_card]
  exact he.le.trans (Nat.card_le_card_of_injective f hf)

/-- A primitive element for a finite reduced algebra over a perfect infinite field.
The factors need not be isomorphic or even have the same degree. -/
theorem monogenic [Infinite K] [PerfectField K] [IsReduced R] :
    ∃ x : R, Function.Surjective (Polynomial.aeval (R := K) x) := by
  classical
  have := etale_of_reduced K R
  let L := AlgebraicClosure K
  let H := R →ₐ[K] L
  let P := {p : H × H // p.1 ≠ p.2}
  let U (p : P) := LinearMap.ker (p.val.1.toLinearMap - p.val.2.toLinearMap)
  have h (p : P) : U p ≠ ⊤ := by
    intro he
    apply p.property
    apply AlgHom.ext
    intro x
    have hx : x ∈ U p := he.symm ▸ Submodule.mem_top
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top U h
  let S := Algebra.adjoin K ({x} : Set R)
  let f (h : H) := h.comp S.val
  have hf : Function.Injective f := by
    intro u v huv
    by_contra hne
    apply hx ⟨(u,v),hne⟩
    dsimp only [U]
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
    exact DFunLike.congr_fun huv (⟨x,Algebra.subset_adjoin (Set.mem_singleton x)⟩ : S)
  have hd : finrank K R ≤ finrank K S :=
    (many_embeddings K R L).trans
      ((Nat.card_le_card_of_injective f hf).trans (card_algHom_le_finrank K S L))
  have hs : S.toSubmodule = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm S.toSubmodule.finrank_le hd)
  refine ⟨x, fun y => ?_⟩
  have hy : y ∈ Algebra.adjoin K ({x} : Set R) :=
    show y ∈ S.toSubmodule from hs.symm ▸ Submodule.mem_top
  rwa [Algebra.adjoin_singleton_eq_range_aeval] at hy

end Algebra

section Finite
variable (K B : Type) [NontriviallyNormedField K] [CompleteSpace K]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
    [Algebra K B] [ContinuousSMul K B] [Module.Finite K B]

/-- A finite algebra is a finite projective nilpotent thickening of its
reduction, with a continuous algebra section and continuous dual coordinates. -/
theorem finite_split [PerfectField K] :
    ∃ (n : ℕ) (d : SplitNil (B ⧸ nilradical B) B (Fin n)),
      ∀ x : K, d.inc (algebraMap K _ x) = algebraMap K B x := by
  let C := B ⧸ nilradical B
  have : IsArtinianRing B := .of_finite K B
  have : IsArtinianRing C := .of_finite K C
  have : IsReduced C := (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical ⊥)
  have : ContinuousSMul K C := continuousSMul_of_algebraMap K C
    ((QuotientRing.isOpenQuotientMap_mk (nilradical B)).continuous.comp (continuous_algebraMap K B))
  have : T1Space C := (Ideal.Quotient.t1Space_iff _).mpr
    (((nilradical B).restrictScalars K).isClosed_of_finiteDimensional)
  have : IsSemisimpleRing C := IsArtinianRing.isSemisimpleRing_of_isReduced C
  have := etale_of_reduced K C
  have hn := IsArtinianRing.isNilpotent_nilradical B
  let i : C →ₐ[K] B := Algebra.FormallySmooth.lift _ hn (AlgHom.id K C)
  let r : B →ₐ[K] C := Ideal.Quotient.mkₐ K _
  have hr : r.comp i = AlgHom.id K C := Algebra.FormallySmooth.comp_lift _ hn _
  have hi : ∀ x, r (i x) = x := fun x => DFunLike.congr_fun hr x
  have hnil (y : B) : IsNilpotent (y - i (r y)) := by
    apply mem_nilradical.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change r (y - i (r y)) = 0
    rw [map_sub,hi,sub_self]
  let _ : Algebra C B := i.toRingHom.toAlgebra
  have : IsScalarTower K C B := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  have : Module.Finite C B := Module.Finite.of_restrictScalars_finite K C B
  obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' C B
  obtain ⟨g,hg⟩ := IsSemisimpleModule.lifting_property f hf LinearMap.id
  let v := Pi.basisFun C (Fin n)
  let L (j : Fin n) := (v.coord j).comp g
  refine ⟨n, ⟨i.toRingHom,r.toRingHom,?_,?_,hi,hnil,fun j => f (v j),
    fun j => (L j).toAddMonoidHom, ?_, ?_, ?_⟩, fun x => i.commutes x⟩
  · exact i.toLinearMap.continuous_of_finiteDimensional
  · exact r.toLinearMap.continuous_of_finiteDimensional
  · intro j
    exact ((L j).restrictScalars K).continuous_of_finiteDimensional
  · intro j x y
    exact (L j).map_smul x y
  · intro y
    have he := congrArg f (v.sum_repr (g y))
    rw [map_sum] at he
    simp only [map_smul] at he
    exact he.trans (LinearMap.congr_fun hg y)

end Finite
end LocalPerfectoid.ScottishBook.Quot32
