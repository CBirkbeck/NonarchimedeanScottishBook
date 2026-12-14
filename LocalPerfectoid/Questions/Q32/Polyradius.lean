module

public import LocalPerfectoid.Questions.Q32.IndMain32
public import LocalPerfectoid.Questions.Q32.SplitDescent
public import TauCeti.RingTheory.Affinoid.Polyradius

/-! # Problem 32 at arbitrary polyradii in the divisible hull of the value group -/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.Huber.CompletedTensor
open Desc32 Ind32

variable (K A : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [Algebra K A]
    (hA : Continuous (algebraMap K A)) (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]
    [IsPerfectoidTateRing p A]

include p hA

/-- The presentation can be purely algebraic. Each variable has its own
exponent and scalar, and the kernel is unrestricted. -/
theorem problem32_polyradius {B : Type} [NormedCommRing B] [NormedAlgebra K B]
    [IsUltrametricDist B] [CompleteSpace B] {σ : Type} [Finite σ] (r : σ → ℝ)
    (hr : ∀ i, ∃ n : ℕ, 0 < n ∧ ∃ c : Kˣ, r i ^ n = ‖(c : K)‖)
    (π : _root_.MvPowerSeries.IsRestricted.subring (R := K) r →ₐ[K] B)
    (hπ : Function.Surjective π) :
    letI := IsAdicHom.of_isTateRing hA
    letI := IsTateRing.of_normedAlgebra K B
    letI := tensorDiscAdic K B
    IsSheafyRing (CompletedTensor K A B) :=
  problem32 K A hA p ((isAffinoidAlgebra_isRestricted_of_pow_eq_norm hr).of_surjective π hπ)

variable (R : Type) [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
  [IsTateRing R] [CompleteSpace R] [T2Space R]

set_option maxHeartbeats 1000000 in
/-- The strictification criterion. A single continuous linear splitting
into a strict tensor product gives sheafiness on every rational chart
downstairs. There need be no map from the upstairs field K to R. -/
theorem problem32_split_descent {B : Type} [NormedCommRing B] [NormedAlgebra K B]
    [IsUltrametricDist B] [CompleteSpace B] (hB : IsAffinoidAlgebra K B)
    (hs : letI := IsAdicHom.of_isTateRing hA
          letI := IsTateRing.of_normedAlgebra K B
          letI := tensorDiscAdic K B
          ∃ i : R →+* CompletedTensor K A B, LinearlySplit i) : IsSheafyRing R := by
  let _ := IsAdicHom.of_isTateRing hA
  let _ := IsTateRing.of_normedAlgebra K B
  let _ := tensorDiscAdic K B
  obtain ⟨n,π,hπ⟩ := (isAffinoidAlgebra_iff K B).mp hB
  let _ := gaussDiscAdic K n
  have _ := stable_tensor (K := K) A p n
  have _ := TauCeti.MvPowerSeries.isNoetherianRing_isRestricted_subring (K := K)
    (c := fun _ : Fin n => 1)
  have ha : IsOpenQuotientMap (RingHom.id A) := .id
  have hb : IsOpenQuotientMap π.toRingHom := hB.isOpenQuotientMap π hπ
  have hi : (RingHom.id A).comp (algebraMap K A) = algebraMap K A := rfl
  have hj : π.toRingHom.comp (algebraMap K (Disc K (Fin n))) = algebraMap K B :=
    RingHom.ext π.commutes
  obtain ⟨i,h⟩ := hs
  have hgood : Good (RingHom.ker π.toRingHom) (inr K A (Disc K (Fin n))) :=
    problem32_charts K A hA p n _
  apply sheafy_of_linearlySplit (Descended (RingHom.ker π.toRingHom) (inr K A (Disc K (Fin n))))
    Descended.chart (Descended.closed (Good.ideal hgood)) h
  refine ⟨CompletedTensor K A (Disc K (Fin n)),inferInstance,inferInstance,inferInstance,
    inferInstance,_,_,.base,isOpenQuotientMap_map hi hj ha hb,?_⟩
  have h0 : RingHom.ker (RingHom.id A) = ⊥ :=
    Ideal.ext fun x ↦ RingHom.mem_ker.trans Ideal.mem_bot.symm
  rw [ker_map hi hj ha hb, h0, Ideal.map_bot, bot_sup_eq]

end LocalPerfectoid.ScottishBook
end
