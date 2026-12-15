module
public import LocalPerfectoid.Questions.Q20.LatticeTrace
public import LocalPerfectoid.Questions.Q20.ScaledRoot
public import LocalPerfectoid.Questions.Q20.TwentySplit

/-! # Perfectoid uniform completion for the full Kummer algebra of any unit -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Kummer
open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {p : ℕ} [hp : Fact p.Prime] {A B : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A] [CommRing B] [Algebra A B]
    (hu : IsUnit (p:A)) (u : (powerBoundedSubring A)ˣ)
    (b : PowerBasis A B) (hd : b.dim = p) (hb : b.gen^p = algebraMap A B (u.val:A))
local notation "S" => powerBoundedSubring A
local notation "T" => plus A B
local notation "φ" => RingHom.comp (algebraMap A B) (Subring.subtype (powerBoundedSubring A))

include hu hd hb in
set_option maxHeartbeats 1200000 in
theorem frobenius_plus (x : T) : ∃ y : T, (p:T) ∣ x-y^p := by
  obtain ⟨D⟩ := data_of_perfectoid p A
  let L := D.lattice φ u b.gen
  have hB : IsUnit (p:B) := by rw [← map_natCast (algebraMap A B)];exact hu.map _
  have hL (a : L) : a.val ∈ T :=
    (D.integral hp.out φ u b.gen hB hb a).map L.subtype
  let j := L.subtype.codRestrict (T).toSubring hL
  apply D.unscale (algebraMap S (T)) hB _ x
  intro z
  have hz := D.scaled_mem u b hd hb hB (show (φ).IsIntegralElem z.val from z.property)
    1 Nat.zero_lt_one
  obtain ⟨y,hy⟩ := D.surjective hp.out φ u b.gen hB hb ⟨_,hz⟩
  have h := map_dvd j hy
  rw [map_natCast,map_sub,map_pow] at h
  exact ⟨j y,h⟩

include hu hd hb in
theorem perfectoid_powerBasis [Algebra.IsIntegral A B]
    (w : S) (hw : IsPseudoUniformizer (w:A)) : PerfectoidCompletion B w p hw := by
  obtain ⟨v,hv,hdv,_⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (p := p) (R := A)
  apply completion_of_surjective B w hw v hv hdv
  intro x
  obtain ⟨y,hy⟩ := frobenius_plus hu u b hd hb x
  refine ⟨y,dvd_trans ?_ hy⟩
  simpa only [parameter,map_pow,map_natCast] using
    map_dvd (algebraMap (powerBoundedSubring A) (plus A B)) hdv

include hu in
set_option maxHeartbeats 1200000 in
/-- No p-th root of u or primitive p-th root of unity in A is needed. -/
theorem perfectoid_full [Nontrivial A] (w : S) (hw : IsPseudoUniformizer (w:A)) :
    letI : Module.Finite A (Data.full p (S).subtype u) :=
      (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow_sub_C (u.val:A) hp.out.ne_zero)).finite
    letI : Algebra.IsIntegral A (Data.full p (S).subtype u) := Algebra.IsIntegral.of_finite _ _
    PerfectoidCompletion (Data.full p (S).subtype u) w p hw := by
  let E : PowerBasis A (Data.full p (S).subtype u) :=
    AdjoinRoot.powerBasis' (Polynomial.monic_X_pow_sub_C (u.val:A) hp.out.ne_zero)
  have : Module.Finite A (Data.full p (S).subtype u) := E.finite
  have : Algebra.IsIntegral A (Data.full p (S).subtype u) := Algebra.IsIntegral.of_finite _ _
  have he : E.gen^p = algebraMap A (Data.full p (S).subtype u) (u.val:A) :=
    Data.generator_pow (p := p) (S).subtype u
  exact perfectoid_powerBasis hu u E (Polynomial.natDegree_X_pow_sub_C _) he w hw

end ScottishTwenty.Kummer
end
