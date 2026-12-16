module
public import LocalPerfectoid.Questions.Q20.ComparePurity
public import LocalPerfectoid.Questions.Q20.ReflectPurity

/-! # Descent of perfectoidness from an adically faithfully flat integral cover -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open TauCeti TauCeti.Huber TauCeti.Perfectoid Function TensorProduct Shell.OpenTensor Topology
open scoped nonZeroDivisors

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000

variable {p : ℕ} [hp : Fact p.Prime]
    {A B S : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] [CompleteSpace B] [T2Space B] [IsUniform B] [Algebra A B]
    [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [Algebra A S]
    [UniformSpace (S ⊗[A] B)] [IsUniformAddGroup (S ⊗[A] B)] [IsTopologicalRing (S ⊗[A] B)]
    [IsModuleTopology S (S ⊗[A] B)] [CompleteSpace (S ⊗[A] B)] [T2Space (S ⊗[A] B)]
    [IsTateRing (S ⊗[A] B)] [IsPerfectoidTateRing p (S ⊗[A] B)]

local notation "E" => S ⊗[A] B
local notation "R" => powerBoundedSubring A
local notation "T" => powerBoundedSubring (E)
local notation "ι" => incl A B S

/-- The cover is tested on the integral lattices. The natural map of
the original algebras only needs to be a topological embedding. -/
theorem descend_perfectoid (hB : Continuous (algebraMap A B)) (hi : IsEmbedding (ι))
    {C : Type} [CommRing C] [Algebra R C] [Algebra C S]
    (hS : ∀ r : R, algebraMap C S (algebraMap R C r) = algebraMap A S r)
    (hs : IsOpen ((algebraMap C S).range : Set S))
    (π t : R) (hπ : IsPseudoUniformizer (π:A)) (ht : IsPseudoUniformizer (t:A))
    (ht' : t^p = π) (hd : π^p ∣ (p:R))
    [IsLocalization.Away (algebraMap R C π) S] (hrC : algebraMap R C π ∈ C⁰)
    (hf : FlatAt π C) (hC : algebraMap R C π ^ p ∣ (p:C))
    (hφ : Bijective (frobeniusModPow p hC)) :
    IsPerfectoidTateRing p B := by
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  have : IsUniform E := IsPerfectoidTateRing.isUniform p
  let f := pbMap hB
  let g := (pbMap hi.continuous).comp f
  let := g.toAlgebra
  have hT (r : R) : algebraMap T E (algebraMap R T r) = ι (algebraMap A B r) := rfl
  have hπ' : IsPseudoUniformizer ((algebraMap R T π):E) :=
    (hπ.map hB).map hi.continuous
  have hrT : algebraMap R T π ∈ (T)⁰ :=
    mem_nonZeroDivisors_of_injective (T).subtype_injective hπ'.isUnit.mem_nonZeroDivisors
  have ho : IsOpen ((algebraMap T E).range : Set E) := by
    change IsOpen ((T).subtype.range : Set E)
    rw [Subring.range_subtype]
    exact isOpen_powerBoundedSubring _
  have hb (z : T) : IsPowerBounded (algebraMap T E z) := mem_powerBoundedSubring.mp z.property
  have := IsUniform.isAdicComplete_span_singleton π hπ
  have := IsUniform.isAdicComplete_span_singleton (algebraMap R T π) hπ'
  have := (R).isLocalizationAway_of_isOpen (isOpen_powerBoundedSubring A) π
    hπ.isTopologicallyNilpotent hπ.isUnit
  have := (T).isLocalizationAway_of_isOpen (isOpen_powerBoundedSubring E)
    (algebraMap R T π) hπ'.isTopologicallyNilpotent hπ'.isUnit
  have hft : (f t ^ p) ^ p ∣ (p:powerBoundedSubring B) := by
    rw [←map_pow,ht']
    simpa only [map_pow,map_natCast] using map_dvd f hd
  apply perfectoid_of_lifts hi (f t) (ht.map hB) hft
  intro x y z hy
  have hm : ι ((f t:B)^p) = algebraMap T E (algebraMap R T π) := by
    rw [hT,←ht',Subring.coe_pow,map_pow (algebraMap A B)]
    rfl
  rw [hm] at hy
  obtain ⟨a,w,hw⟩ :=
    compare_lattices hT hS ho hs hb hrT hrC hf hd hC hφ t ht' y z x hy
  exact ⟨a,w,hw⟩

end ScottishTwenty.Purity
end
