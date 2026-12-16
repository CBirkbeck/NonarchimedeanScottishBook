module
public import LocalPerfectoid.Questions.Q20.AffineFixed
public import LocalPerfectoid.Questions.Q20.NilCover

/-! # Solvable splitting of all elements in the seminormalization of a radical algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Finset

namespace Radical
open Polynomial

variable {m p : ℕ} [hp : Fact p.Prime] {A B : Type}
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] {a : A} {j : AdjoinRoot (X^m-C a) →ₐ[A] B}

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 220000 in
/-- The splitting algebra may be ramified, and no primitive root is assumed in A. -/
theorem split (hu : IsUnit (p:A)) (hm : 0 < m) (hs : SwanSeminormal B)
    (h : Subintegral j.toRingHom) (b : B) : Split (A := A) b := by
  have : NeZero m := ⟨hm.ne'⟩
  let _ := Fintype.ofFinite (Aff m)
  have hA : SwanSeminormal A := Laurent.perfectoid_swan (p := p)
  have : IsReduced A := reduced_of_swan hA
  have : IsReduced B := reduced_of_swan hs
  have : IsIntegrallyClosedIn B B :=
    isIntegrallyClosedIn_iff.mpr ⟨fun _ _ h ↦ h,fun {_} _ ↦ ⟨_,rfl⟩⟩
  have hj : Injective (algebraMap A B) := by
    have hi : Injective (algebraMap A (AdjoinRoot (X^m-C a))) := by
      cases subsingleton_or_nontrivial A with
      | inl _ => exact fun _ _ _ ↦ Subsingleton.elim _ _
      | inr _ =>
        apply AdjoinRoot.of.injective_of_monic_of_degree_pos (monic_X_pow_sub_C a hm.ne')
        rw [degree_X_pow_sub_C hm]
        exact_mod_cast hm
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨n,hn⟩ := h.support (algebraMap A _ x) ((j.commutes x).trans hx)
    apply IsReduced.eq_zero
    exact ⟨n,hi (by rw [map_pow,hn,map_zero])⟩
  have huB : IsUnit (p:B) := by rw [← map_natCast (algebraMap A B)];exact hu.map _
  have hmA : IsUnit (m:A) := unit_nat hu hm
  have hmB : IsUnit (m:B) := by rw [← map_natCast (algebraMap A B)];exact hmA.map _
  obtain ⟨R,_,_,_,_,z,hBR,_,_,hw,hz⟩ := Tame.characters huB hm hmB
  let _ : Algebra A R := ((algebraMap B R).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let y := algebraMap B R (j (AdjoinRoot.root (X^m-C a)))
  have hy : y^m = algebraMap A R a := by
    unfold y
    rw [← map_pow,Tame.root_eq,← IsScalarTower.algebraMap_apply]
  have hi : Injective (algebraMap A R) := hBR.comp hj
  let D := Algebra.adjoin A ({shifted z,rotated z y} : Set (Aff m → R))
  obtain ⟨act,hcomm,hInv⟩ := invariant z y hw hy hi hmA hA (Descent.perfect_residue p) hz
  have : IsReduced D := by
    constructor
    intro x hx
    exact Subtype.ext (IsReduced.eq_zero x.val (hx.map D.val))
  have hi' : Injective (algebraMap A D) :=
    fun _ _ h ↦ hi (congrArg (fun d : D ↦ d.val 1) h)
  let t : D := ⟨rotated z y,Algebra.subset_adjoin (by simp)⟩
  have ht : t^m = algebraMap A D a := Subtype.ext (rotated_pow z y hw hy)
  have he : aeval t (X^m-C a) = 0 := by rw [map_sub,map_pow,aeval_X,aeval_C,ht,sub_self]
  let g := AdjoinRoot.liftAlgHom (X^m-C a) (Algebra.ofId A D) t he
  let r : D →ₐ[A] R := (Pi.evalAlgHom A (fun _ : Aff m ↦ R) 1).comp D.val
  have rt : r t = y := by
    change z^(0:ZMod m).val * y = y
    rw [ZMod.val_zero,pow_zero,one_mul]
  have eq : r.toRingHom.comp g.toRingHom = (algebraMap B R).comp j.toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro x
      change r (g (algebraMap A _ x)) = algebraMap B R (j (algebraMap A _ x))
      rw [g.commutes,r.commutes,j.commutes,← IsScalarTower.algebraMap_apply]
    · change r (g (AdjoinRoot.root _)) = y
      exact (congrArg r (AdjoinRoot.liftAlgHom_root (X^m-C a) (Algebra.ofId A D) t he)).trans rt
  apply split_of_nil_kernel (j := j) (Aff m) (unit_nat hu Fintype.card_pos) hA hi' g _ hs h.swanMap b
  intro x hx
  apply h.support
  apply hBR
  change ((algebraMap B R).comp j.toRingHom) x = _
  rw [← eq,RingHom.comp_apply]
  change r (g x) = _
  rw [hx,map_zero,map_zero]

end Radical
end ScottishTwenty.Solvable
end
