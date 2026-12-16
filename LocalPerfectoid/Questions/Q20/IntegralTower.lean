module
public import LocalPerfectoid.Questions.Q20.Inertia
public import LocalPerfectoid.Questions.Q20.CompletionCriterion
public import LocalPerfectoid.Questions.Q20.TameCyclic
public import TauCeti.RingTheory.Huber.Completion.Uniform

/-! # Comparing integral lattices across an intermediate perfectoid Tate ring -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Finset

variable {A K D E : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing K] [UniformSpace K] [IsUniformAddGroup K]
    [IsTopologicalRing K] [IsTateRing K] [CompleteSpace K] [T2Space K]
    [CommRing D] [UniformSpace D] [IsTopologicalRing D] [IsTateRing D]
    [Algebra A K] [Algebra A D] [Algebra K D] [IsScalarTower A K D]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A] [IsPerfectoidTateRing p K]
local notation "S" => powerBoundedSubring A
local notation "T" => powerBoundedSubring K

include hp in
theorem unit_nat (hu : IsUnit (p:A)) {n : ℕ} (hn : 0 < n) : IsUnit (n:A) := by
  have : IsIntegralPerfectoid p (S) :=
    (isRingOfIntegralElements_powerBoundedSubring A).isIntegralPerfectoid
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : p ∣ n
    · obtain ⟨k,rfl⟩ := h
      have hk := Nat.pos_of_mul_pos_left hn
      have hlt := Nat.mul_lt_mul_of_pos_right hp.out.one_lt hk
      rw [one_mul] at hlt
      rw [Nat.cast_mul]
      exact hu.mul (ih k hlt hk)
    · rw [← map_natCast (algebraMap (S) A)]
      have hn' : IsUnit (n:S) := Tame.unit_order hn (hp.out.coprime_iff_not_dvd.mpr h).symm
      exact hn'.map _

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]
    [IsUniformAddGroup K] [CompleteSpace K] [T2Space K] in
theorem integral_intermediate (G : Type) [Group G] [Fintype G]
    [MulSemiringAction G D] [ContinuousConstSMul G D] [Algebra.IsInvariant A D G]
    (h : IsEmbedding (algebraMap A D)) (hk : IsEmbedding (algebraMap K D)) :
    ∀ x : T, IsIntegral (S) x.val := by
  obtain ⟨s,hse,hsi⟩ := Descent.pb_cover G h
  have hcomp : (powerBoundedSubring D).subtype.comp s = algebraMap (S) D := by
    apply RingHom.ext
    intro a
    exact hse a
  have : IsScalarTower (S) K D := IsScalarTower.of_algebraMap_eq
    (fun a ↦ IsScalarTower.algebraMap_apply A K D a.val)
  intro x
  apply IsIntegral.tower_bot hk.injective
  obtain ⟨w,hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := K)
  let y : powerBoundedSubring D :=
    ⟨algebraMap K D x.val, mem_powerBoundedSubring.mpr (IsPowerBounded.map_of_isPseudoUniformizer
      hw hk.continuous.continuousAt (mem_powerBoundedSubring.mp x.property))⟩
  have hy := (hsi y).map (powerBoundedSubring D).subtype
  rw [hcomp] at hy
  exact hy

variable [CommRing E] [Algebra A E] [Algebra K E] [IsScalarTower A K E]

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]
    [IsUniformAddGroup K] [CompleteSpace K] [T2Space K] in
theorem plus_eq (h : Continuous (algebraMap A K))
    (ht : ∀ x : T, IsIntegral (S) x.val) (x : E) :
    IsIntegral (S) x ↔ IsIntegral (T) x := by
  obtain ⟨w,hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  let s := ((algebraMap A K).comp (S).subtype).codRestrict (T) (fun a ↦
    mem_powerBoundedSubring.mpr <| IsPowerBounded.map_of_isPseudoUniformizer
      hw h.continuousAt (mem_powerBoundedSubring.mp a.property))
  let _ := s.toAlgebra
  have : IsScalarTower (S) (T) K := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : IsScalarTower (S) (T) E := IsScalarTower.of_algebraMap_eq (fun a ↦
    IsScalarTower.algebraMap_apply A K E a.val)
  have : Algebra.IsIntegral (S) (T) :=
    ⟨fun y ↦ IsIntegral.tower_bot (show Injective (algebraMap (T) K) from Subtype.val_injective)
      (ht y)⟩
  exact ⟨fun hx ↦ hx.tower_top, fun hx ↦ isIntegral_trans x hx⟩

theorem tower [Algebra.IsIntegral A E] [Algebra.IsIntegral K E]
    (hu : IsUnit (p:A)) (h : Continuous (algebraMap A K))
    (ht : ∀ x : T, IsIntegral (S) x.val)
    (v : T) (hv : IsPseudoUniformizer (v:K))
    (hc : PerfectoidCompletion E v p hv)
    (w : S) (hw : IsPseudoUniformizer (w:A)) :
    PerfectoidCompletion E w p hw := by
  have hu' : IsUnit (p:K) := by rw [← map_natCast (algebraMap A K)]; exact hu.map _
  rw [completion_iff_mod_p v hv hu'] at hc
  rw [completion_iff_mod_p w hw hu]
  intro x
  obtain ⟨y,z,hz⟩ := hc ⟨x.val, (plus_eq h ht x.val).mp x.property⟩
  refine ⟨⟨y.val, (plus_eq h ht y.val).mpr y.property⟩,
    ⟨z.val, (plus_eq h ht z.val).mpr z.property⟩, Subtype.ext ?_⟩
  have he := congrArg (plus K E).val hz
  rw [map_sub,map_pow,map_mul,map_natCast] at he
  rw [Subalgebra.coe_sub, Subalgebra.coe_pow, Subalgebra.coe_mul,
    show ((p:plus A E):E) = (p:E) from map_natCast (plus A E).val p]
  exact he

end ScottishTwenty.Solvable
end
