module

public import LocalPerfectoid.Shared.PerfectPolyFrob
public import TauCeti.RingTheory.Huber.Completion.Basic
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Perfectoidness of the completed Gauss algebra

For any monoid on which multiplication by p is bijective, the completed
Gauss algebra over a perfectoid Tate ring is perfectoid. This works also
in mixed characteristic, and allows any number of variables.
-/

@[expose] public section
namespace LocalPerfectoid.PerfectPoly
noncomputable section
open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology AddMonoidAlgebra UniformSpace
set_option maxHeartbeats 1400000

section Completion

variable {R T : Type*} [CommRing R] [CommRing T] [UniformSpace R]
  [IsUniformAddGroup R] [IsTopologicalRing R]
  (i : T →+* R) (P : PairOfDefinition R) (hP : P.ringOfDefinition = i.range)

def into (hP : P.ringOfDefinition = i.range) : T →+* P.completionRingOfDefinition :=
  (Completion.coeRingHom.comp i).codRestrict _ (fun x =>
    P.coe_mem_completionRingOfDefinition_iff.mpr (hP.symm ▸ ⟨x,rfl⟩))

theorem into_val (x : T) :
    (into i P hP x : Completion R) = Completion.coeRingHom (i x) := rfl

theorem reflect_dvd (hi : Function.Injective i) {w x : T} (hu : IsUnit (i w))
    (hd : into i P hP w ∣ into i P hP x) : w ∣ x := by
  let c : R →+* Completion R := Completion.coeRingHom
  obtain ⟨a,ha⟩ := hd
  have hx : c (i x) = c (i w) * (a : Completion R) :=
    congrArg (fun b : P.completionRingOfDefinition => (b : Completion R)) ha
  have he : c (↑hu.unit⁻¹ * i x) = (a : Completion R) := by
    rw [map_mul,hx,←mul_assoc,← map_mul,hu.val_inv_mul,map_one,one_mul]
  have hm := P.coe_mem_completionRingOfDefinition_iff.mp
    (show c (↑hu.unit⁻¹ * i x) ∈ P.completionRingOfDefinition by rw [he]; exact a.property)
  rw [hP] at hm
  obtain ⟨y,hy⟩ := hm
  refine ⟨y,hi ?_⟩
  rw [map_mul,hy,← mul_assoc,hu.mul_val_inv,one_mul]

theorem approx {w : T} (hu : IsUnit (i w)) (x : P.completionRingOfDefinition) :
    ∃ a : T, into i P hP w ∣ x - into i P hP a := by
  let c : R →+* Completion R := Completion.coeRingHom
  let f := fun y : Completion R => c ↑hu.unit⁻¹ * ((x : Completion R) - y)
  have hf : Continuous f := continuous_const.mul (continuous_const.sub continuous_id)
  have hU := (P.isOpen_completionRingOfDefinition.preimage hf).mem_nhds
    (show (x : Completion R) ∈ f ⁻¹' (P.completionRingOfDefinition : Set (Completion R))
      by simp only [Set.mem_preimage,f,sub_self,mul_zero]; exact P.completionRingOfDefinition.zero_mem)
  obtain ⟨y,hy⟩ := Completion.denseRange_coe.mem_nhds hU
  have hb : f (c y) ∈ P.completionRingOfDefinition := hy
  have he : c (i w) * f (c y) = (x : Completion R) - c y := by
    unfold f
    rw [← mul_assoc,← map_mul,hu.mul_val_inv,map_one,one_mul]
  have hm : c y ∈ P.completionRingOfDefinition := by
    rw [← sub_sub_cancel (x : Completion R) (c y), ← he]
    exact P.completionRingOfDefinition.sub_mem x.property
      (P.completionRingOfDefinition.mul_mem (into i P hP w).property hb)
  have hr := P.coe_mem_completionRingOfDefinition_iff.mp hm
  rw [hP] at hr
  obtain ⟨a,rfl⟩ := hr
  exact ⟨a,⟨f (c (i a)),hb⟩,Subtype.ext he.symm⟩


variable [IsTateRing R]

theorem completion_perfectoid {p : ℕ} [hp : Fact p.Prime] {w : T}
    (hi : Function.Injective i) (ho : IsOpen (i.range : Set R)) (hb : Huber.IsBounded (i.range : Set R))
    (hu : IsPseudoUniformizer (i w)) (hd : w^p ∣ (p:T))
    (hs : ∀ x : T, ∃ y, w^p ∣ x - y^p) (hn : ∀ x : T, w^p ∣ x^p → w ∣ x) :
    IsPerfectoidTateRing p (Completion R) := by
  obtain ⟨Q,hQ⟩ := (exists_pairOfDefinition_ringOfDefinition_eq_iff _).mpr ⟨ho,hb⟩
  let j := into i Q hQ
  have hj : IsPseudoUniformizer (j w : Completion R) := hu.map Completion.continuous_coeRingHom
  have hd' : j w ^ p ∣ (p:Q.completionRingOfDefinition) := by
    simpa only [map_pow,map_natCast] using map_dvd j hd
  have hb' := Q.completion.isBounded_ringOfDefinition
  rw [Q.completion_ringOfDefinition] at hb'
  have hwu : IsUnit (i (w^p)) := by rw [map_pow]; exact hu.isUnit.pow _
  refine IsPerfectoidTateRing.of_bijective_frobeniusModPow
    Q.isOpen_completionRingOfDefinition hb' hj hd'
    ⟨(frobeniusModPow_injective_iff hd').mpr ?_,(frobeniusModPow_surjective_iff hd').mpr ?_⟩
  · intro x hx
    obtain ⟨a,ha⟩ := approx i Q hQ hwu x
    change j (w ^ p) ∣ x - j a at ha
    rw [map_pow] at ha
    have ht : j w ^ p ∣ (j a) ^ p := by
      simpa only [sub_sub_cancel] using dvd_sub hx (ha.trans (sub_dvd_pow_sub_pow _ _ p))
    have hr : w ^ p ∣ a ^ p :=
      reflect_dvd i Q hQ hi hwu (by rw [map_pow,map_pow]; exact ht)
    simpa only [sub_add_cancel] using dvd_add
      ((dvd_pow_self _ hp.out.ne_zero).trans ha) (map_dvd j (hn a hr))
  · intro x
    obtain ⟨a,ha⟩ := approx i Q hQ hwu x
    obtain ⟨b,hb⟩ := hs a
    refine ⟨j b,?_⟩
    change j (w ^ p) ∣ x - j a at ha
    have hm := map_dvd j hb
    rw [map_sub,map_pow j b] at hm
    rw [← map_pow j w]
    convert dvd_add ha hm using 1
    ring

end Completion

attribute [local instance] intAlg away uniformSpace isUniformAddGroup isTopologicalRing isTateRing

variable (A M : Type*) [CommRing A] [AddCommMonoid M] [UniformSpace A]
  [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]

omit [IsUniformAddGroup A] in
theorem continuous_scalar [IsUniform A] :
    Continuous (singleZeroRingHom (R := A) (M := M)) := by
  classical
  apply continuous_of_continuousAt_zero (singleZeroRingHom (R := A) (M := M))
  rw [ContinuousAt, map_zero]
  refine (hasBasis A M).tendsto_right_iff.mpr ?_
  intro U hU
  filter_upwards [hU] with a ha
  intro m
  change (single (0 : M) a).coeff m ∈ U
  rw [coeff_single,Finsupp.single_apply]
  split
  · exact ha
  · exact mem_of_mem_nhds hU

variable [CompleteSpace A] [T2Space A]

theorem perfectoid (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    (h : Function.Bijective (fun m : M => p • m)) :
    IsPerfectoidTateRing p (Completion A[M]) := by
  have := IsPerfectoidTateRing.isUniform (R := A) p
  obtain ⟨π,hπ,hd,hs,hi⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (p := p) (R := A)
  have hu : IsPseudoUniformizer (inc A M (singleZeroRingHom π)) := by
    rw [inc_s]
    exact hπ.map (continuous_scalar A M)
  refine completion_perfectoid (inc A M) (inc_inj A M)
    (isOpen_range_algebraMap_of_hasBasis (basis_pow A M))
    (isBounded_range_algebraMap_of_hasBasis (basis_pow A M))
    hu ?_ (poly_surj h.2 hd hs) (poly_inj h.1 hd hi)
  simpa only [map_pow,map_natCast] using map_dvd (singleZeroRingHom (M := M)) hd

end
end LocalPerfectoid.PerfectPoly
