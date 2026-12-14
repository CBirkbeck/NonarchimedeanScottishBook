module

public import LocalPerfectoid.Questions.Q32.Quot32Nil
public import LocalPerfectoid.Questions.Q32.Quot32Present
public import LocalPerfectoid.Questions.Q32.Desc32Principal
public import TauCeti.RingTheory.Perfectoid.Field

/-!
# Problem 32 for every finite coefficient algebra

A finite algebra over a perfectoid field is a split nilpotent extension
of a monogenic reduced algebra. Its presentation by a principal quotient
of a disc therefore reduces Laurent descent to strict multiplication
on rational charts.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.ScottishBook
open TauCeti.Huber TauCeti.Perfectoid TauCeti.Huber.CompletedTensor Desc32 Quot32

local notation:max "Disc" n:max K:max =>
  _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin n => 1)

variable (K A : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [IsTateRing A]
    [NormedAlgebra K A] (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]

include p in
theorem Quot32.perfect [IsPerfectoidField p K] : PerfectField K := by
  rcases CharP.exists' K with h | ⟨q,hq,hchar⟩
  · infer_instance
  · have he : (p : K) ^ q = (p : K) := map_natCast (frobenius K q) p
    have h0 : (p : K) = 0 := by
      by_contra hn
      have hh := pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.mpr hn)
        (IsPerfectoidField.norm_natCast_lt_one p K) hq.out.one_lt
      rw [← norm_pow,he,pow_one] at hh
      exact lt_irrefl _ hh
    have hpq := (Nat.prime_dvd_prime_iff_eq hq.out (Fact.out : p.Prime)).mp
      ((CharP.cast_eq_zero_iff K q p).mp h0)
    subst q
    have : PerfectRing K p := isPerfectoidField_iff_perfectRing.mp inferInstance
    exact PerfectRing.toPerfectField K p

include p in
/-- Split finite projective nilpotent thickenings of arbitrary analytic
hypersurfaces, in either characteristic and any number of variables. -/
theorem problem32_thickened_hypersurface
    {R B ι : Type} [CommRing R] [CommRing B] [TopologicalSpace R] [TopologicalSpace B]
    [IsTopologicalRing R] [IsTopologicalRing B] [IsTateRing B] [Algebra K R] [Algebra K B]
    [IsAdicHom (algebraMap K R)] [IsAdicHom (algebraMap K B)] [Fintype ι]
    (n : ℕ) (q : Disc n K →+* R) (hq : IsOpenQuotientMap q)
    (he : q.comp (algebraMap K _) = algebraMap K R) (hk : (RingHom.ker q).IsPrincipal)
    (d : SplitNil R B ι) (hd : ∀ x, d.inc (algebraMap K R x) = algebraMap K B x) :
    letI := tensorDiscAdic K A
    IsSheafyRing (CompletedTensor K A B) := by
  let _ := tensorDiscAdic K A
  let _ := gaussDiscAdic K n
  have _ := (problem32_gauss_all (A := A) K p n).1
  apply tensor_nil K A q hq he d hd
  intro C _ _ _ _ t ht
  exact Desc32.hypersurface K A p n _ hk ht

variable (B : Type) [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
    [IsTateRing B] [Algebra K B] [IsAdicHom (algebraMap K B)] [Module.Finite K B]

include p in
/-- The finite-dimensional case over any complete perfect nonarchimedean
coefficient field. Neither locality nor reducedness is required. -/
theorem problem32_finite_perfect [PerfectField K] :
    letI := tensorDiscAdic K A
    IsSheafyRing (CompletedTensor K A B) := by
  let _ := tensorDiscAdic K A
  have hK := IsAdicHom.continuous (inferInstance : IsAdicHom (algebraMap K B))
  have := continuousSMul_of_algebraMap K B hK
  obtain ⟨n,d,hd⟩ := finite_split K B
  let R := B ⧸ nilradical B
  have : IsReduced R := (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical ⊥)
  have hR : Continuous (algebraMap K R) :=
    (QuotientRing.isOpenQuotientMap_mk (nilradical B)).continuous.comp hK
  have := IsAdicHom.of_isTateRing hR
  have : ContinuousSMul K R := continuousSMul_of_algebraMap K R hR
  have : T1Space R := (Ideal.Quotient.t1Space_iff _).mpr
    (((nilradical B).restrictScalars K).isClosed_of_finiteDimensional)
  let _ : UniformSpace R := IsTopologicalAddGroup.rightUniformSpace _
  have _ : IsUniformAddGroup R := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace R := FiniteDimensional.completeSpace K R
  obtain ⟨q,a,hq,he,hker⟩ := disc_presentation K R
  exact problem32_thickened_hypersurface K A p 1 q hq he ⟨a,hker⟩ d hd

/-- Problem 32 for arbitrary finite algebras over an arbitrary perfectoid field. -/
theorem problem32_all_finite [IsPerfectoidField p K] :
    letI := tensorDiscAdic K A
    IsSheafyRing (CompletedTensor K A B) := by
  have := Quot32.perfect K p
  exact problem32_finite_perfect K A p B

end LocalPerfectoid.ScottishBook
