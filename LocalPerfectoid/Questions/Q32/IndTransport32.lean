module

public import LocalPerfectoid.Questions.Q32.Desc32Affinoid
public import LocalPerfectoid.Questions.Q32.Desc32Oka
public import LocalPerfectoid.Questions.Q32.IndEnv32

/-!
# Transport of the chart criterion through a change of active variables
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook
open TauCeti.Huber TauCeti.Perfectoid Topology Filter TensorProduct
open Desc32
variable {S T : Type} [CommRing S] [CommRing T]
  {U D : Type} [CommRing U] [UniformSpace U] [IsTopologicalRing U] [IsTateRing U]
  [CommRing D] [UniformSpace D] [IsTopologicalRing D] [IsTateRing D]

theorem Desc32.Tower.pre {b : T →+* U} {t : T →+* D} (h : Tower b t) (a : S →+* T) :
    Tower (b.comp a) (t.comp a) := by
  induction h with
  | base => exact .base
  | chart _ P c ih => exact ih.chart P c

theorem Desc32.Tower.cont {b : T →+* U} {t : T →+* D} [TopologicalSpace T]
    (h : Tower b t) (hb : Continuous b) : Continuous t := by
  induction h with
  | base => exact hb
  | chart _ P c ih => exact (c.continuous_ι P).comp ih

namespace Ind32

set_option maxHeartbeats 1200000
omit [UniformSpace D] [IsTopologicalRing D] [IsTateRing D] in
theorem reindex_inj (e : S ≃+* T) (t : T →+* D) (J : Ideal T)
    (h : letI := (t.comp e.toRingHom).toAlgebra
         Function.Injective ((J.comap e.toRingHom).subtype.rTensor D)) :
    letI := t.toAlgebra
    Function.Injective (J.subtype.rTensor D) := by
  let _ := t.toAlgebra
  let _ := (t.comp e.toRingHom).toAlgebra
  let I := J.comap e.toRingHom
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.of_ringEquiv_symm e
  let i : I ≃ₛₗ[(e : S →+* T)] J := {
    toFun x := ⟨e x,x.property⟩
    invFun y := ⟨e.symm y,show e (e.symm (y : T)) ∈ J by simp⟩
    left_inv x := Subtype.ext (e.symm_apply_apply _)
    right_inv y := Subtype.ext (e.apply_symm_apply _)
    map_add' x y := Subtype.ext (map_add e _ _)
    map_smul' x y := by apply Subtype.ext; exact map_mul e x (y : S) }
  let d : D ≃ₛₗ[(e : S →+* T)] D := {
    toFun := id
    invFun := id
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let l := TensorProduct.congr i d
  let r := TensorProduct.congr e.toSemilinearEquiv d
  have H (x : I ⊗[S] D) :
      J.subtype.rTensor D (l x) = r (I.subtype.rTensor D x) := by
    induction x using TensorProduct.inductionOn with
    | add x y ih jh => simp only [map_add,ih,jh]
    | tmul x y => rfl
  intro x y hxy
  obtain ⟨x,rfl⟩ := l.surjective x
  obtain ⟨y,rfl⟩ := l.surjective y
  rw [H,H] at hxy
  exact congrArg l (h (r.injective hxy))

theorem reindex (e : S ≃+* T) {b : T →+* U} {J : Ideal T}
    (h : IdealCondition (J.comap e.toRingHom) (b.comp e.toRingHom)) :
    IdealCondition J b := by
  intro D _ _ _ _ t ht
  obtain ⟨hc,hi⟩ := h (ht.pre e.toRingHom)
  rw [← Ideal.map_map, Ideal.map_comap_of_surjective _ e.surjective] at hc
  exact ⟨hc, reindex_inj e t J hi⟩

variable [IsUniformAddGroup U] [CompleteSpace U] [T2Space U] [IsStablyUniform U]

theorem quotient_closed_all {b : S →+* U} {I : Ideal S} (h : IdealCondition I b)
    {E : Type} [CommRing E] [UniformSpace E] [IsTopologicalRing E] [IsTateRing E]
    [IsUniformAddGroup E] [CompleteSpace E] (hE : Descended I b E)
    {j : E →+* D} (ht : Tower (RingHom.id E) j) :
    AllLaurentClosed D := by
  have hd := ht.addGroup
  have he := ht.complete
  apply Descended.closed h
  clear hd he
  induction ht with
  | base => exact hE
  | chart _ P c ih => exact ih.chart P c

end Ind32
end LocalPerfectoid.ScottishBook
