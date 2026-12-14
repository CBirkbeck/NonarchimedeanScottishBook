module

public import LocalPerfectoid.Questions.Q32.Polyradius
public import LocalPerfectoid.Questions.Q32.Weighted
public import LocalPerfectoid.Questions.Q32.Monomials
public import LocalPerfectoid.Questions.Q32.ConstantTerm

/-! # Split descent from an extension with weighted series expansions -/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.Huber.CompletedTensor
open ScottishThirtyTwo.Weighted
open Desc32 Ind32

variable {K A L D R : Type}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [IsTateRing A] [CompleteSpace A] [NormedAlgebra K A]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    [NormedCommRing D] [CompleteSpace D] [IsTateRing D] [NormedAlgebra K D]
    [NormedAlgebra L D] [NormOneClass D]
    [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [IsTateRing R] [CompleteSpace R] [T2Space R]

set_option maxHeartbeats 1000000 in
/-- No perfectoidness assumption on the upstairs field or algebra. The same
p-divisible family of monomials gives expansions in the field and algebra. -/
theorem problem32_weighted (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]
    [IsPerfectoidTateRing p A] {I : Type*} (T : I → L) (hT : ∀ i, ∃ t : L, T i = t^p)
    (hL : ∀ x : L, ∃ a : I → K, HasSum (fun i ↦ algebraMap K L (a i) * T i) x ∧
      ∀ i, ‖a i‖ * ‖T i‖ ≤ ‖x‖)
    (f : A →ₐ[K] D) (hc : ∀ a, ‖f a‖ ≤ ‖a‖) (hD : IsPowMul (‖·‖ : D → ℝ))
    (hex : ∀ x : D, ∃ a : I → A, HasSum (fun i ↦ f (a i) * algebraMap L D (T i)) x ∧
      ∀ i, ‖a i‖ * ‖T i‖ ≤ ‖x‖)
    {B : Type} [NormedCommRing B] [NormedAlgebra L B]
    [IsUltrametricDist B] [CompleteSpace B] (hB : IsAffinoidAlgebra L B)
    (hs : letI := IsAdicHom.of_isTateRing (continuous_algebraMap L D)
          letI := IsTateRing.of_normedAlgebra L B
          letI := tensorDiscAdic L B
          ∃ i : R →+* CompletedTensor L D B, LinearlySplit i) : IsSheafyRing R := by
  have : IsPerfectoidField p L :=
    isPerfectoidField_iff_isPerfectoidTateRing.mpr
      (perfectoid_of_expansions (Algebra.ofId K L) T hT
        (by intro x n _; exact norm_pow x n) (fun a ↦ (norm_algebraMap' L a).le) hL)
  have hpow (i : I) : ∃ t : D, algebraMap L D (T i) = t^p := by
    obtain ⟨t,ht⟩ := hT i
    exact ⟨algebraMap L D t,by rw [ht,map_pow]⟩
  have : IsPerfectoidTateRing p D := perfectoid_of_expansions f _ hpow hD hc (by
    intro x
    obtain ⟨a,ha,h⟩ := hex x
    exact ⟨a,ha,fun i ↦ by rw [norm_algebraMap']; exact h i⟩)
  exact problem32_split_descent L D (continuous_algebraMap L D) p R hB hs

set_option maxHeartbeats 1000000 in
/-- With ordered p-divisible exponents, contractive coefficient projections
and isometric monomials, the norm and perfectoidness assertions upstairs
are consequences. A constant-term estimate on finite sums gives the splitting. -/
theorem problem32_graded (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]
    [IsPerfectoidTateRing p A] [IsUltrametricDist D]
    {I : Type*} [AddCommMonoid I] [LinearOrder I] [IsOrderedCancelAddMonoid I]
    (T : I → L) (hi : ∀ i : I, ∃ j, p • j = i)
    (f : A →ₐ[K] D) (ha : IsPowMul (‖·‖ : A → ℝ))
    (E : Expansion (algebraMap K L) T)
    (F : Expansion f.toRingHom (fun i ↦ algebraMap L D (T i)))
    {B : Type} [NormedCommRing B] [NormedAlgebra L B]
    [IsUltrametricDist B] [CompleteSpace B] (hB : IsAffinoidAlgebra L B)
    (hs : letI := IsAdicHom.of_isTateRing (continuous_algebraMap L D)
          letI := IsTateRing.of_normedAlgebra L B
          letI := tensorDiscAdic L B
          ∃ (i : R →+* CompletedTensor L D B) (Z : I → CompletedTensor L D B),
            Series i Z) : IsSheafyRing R := by
  have hT (i : I) : ∃ t, T i = t^p := by
    obtain ⟨j,rfl⟩ := hi i
    exact ⟨T j,E.nsmul p j⟩
  obtain ⟨_,hL⟩ := E.norm_and_expansion
    (by intro x n _; exact norm_pow x n) (fun i n _ ↦ norm_pow (T i) n)
  obtain ⟨hD,hex⟩ := F.norm_and_expansion ha (by
    intro i n _
    rw [← map_pow,norm_algebraMap',norm_algebraMap',norm_pow])
  have hc (a : A) : ‖f a‖ ≤ ‖a‖ := by
    have h := F.norm a 0
    rw [F.zero,mul_one,norm_one,mul_one] at h
    exact h.le
  obtain ⟨i,Z,hZ⟩ := hs
  refine problem32_weighted p T hT hL f hc hD ?_ hB ⟨i,hZ.split⟩
  intro x
  obtain ⟨a,ha',hb⟩ := hex x
  exact ⟨a,ha',fun i ↦ by simpa only [norm_algebraMap'] using hb i⟩

end LocalPerfectoid.ScottishBook
end
