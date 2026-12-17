module
public import LocalPerfectoid.Questions.Q20.TwentyMain
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import LocalPerfectoid.Questions.Q20.Residues
public import TauCeti.Algebra.CharP.Lemmas
public import TauCeti.RingTheory.Huber.OpenIdeal

/-! # The ordinary completion in characteristic p without separatedness -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace Topology

/-- In characteristic p the inverse Frobenius is continuous already
on the possibly non-Hausdorff algebra, by the module topology. -/
theorem perfectoid_completion_charP (p : ℕ) [hp : Fact p.Prime]
    (A B : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] [Algebra A B] [Algebra.IsIntegral A B] [IsModuleTopology A B]
    (h0 : (p : B) = 0) (hs : SwanSeminormal B) : IsPerfectoidTateRing p (Completion B) := by
  rcases subsingleton_or_nontrivial (Completion B) with h | h
  · exact isPerfectoidTateRing_of_subsingleton p _
  let i : B →+* Completion B := Completion.coeRingHom
  have : Nontrivial B := i.domain_nontrivial
  have : CharP B p := (CharP.charP_iff_prime_eq_zero hp.out).mpr h0
  have : CharP (Completion B) p := charP_of_ringHom_of_prime i p
  have := reduced_of_swan hs
  have := perfectRing_of_residue_perfect p hs (Descent.integral_perfect_residue p A)
  let g := (frobeniusEquiv B p).symm.toRingHom
  have hc : Continuous g := by
    apply IsModuleTopology.continuous_of_ringHom (R := A)
    apply continuous_of_continuousAt_zero
    let f := algebraMap A B
    have hu : IsUniform A := IsPerfectoidTateRing.isUniform p
    obtain ⟨w, hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
    let S := powerBoundedSubring A
    have ho := isOpen_powerBoundedSubring A
    have hb : Huber.IsBounded (f '' (S : Set A)) :=
      IsUniform.isBounded_powerBoundedSubring.image_of_isTateRing
        (continuous_algebraMap A B).continuousAt
    have hv := hw.map (continuous_algebraMap A B)
    rw [ContinuousAt, map_zero]
    intro U hU
    obtain ⟨n, hn⟩ := hb.exists_pow_mul_subset hv.isTopologicallyNilpotent hU
    let v := (hw.isUnit.pow n).unit
    have hV : IsOpen ((fun a : A ↦ (↑v⁻¹ : A) ^ p * a) ⁻¹' (S : Set A)) :=
      ho.preimage (continuous_const.mul continuous_id)
    apply Filter.mem_of_superset (hV.mem_nhds (by simp))
    intro a ha
    let x : S := ⟨(↑v⁻¹ : A) ^ p * a, ha⟩
    obtain ⟨y, z, hy⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) x
    have he : (v.val) ^ p * (x : A) = a := by
      change v.val ^ p * ((↑v⁻¹ : A) ^ p * a) = a
      rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
    have hy' : f (x : A) = f (y : A) ^ p := by
      have h := congrArg (f.comp S.subtype) hy
      rw [map_sub, map_pow, map_mul, map_natCast, h0, zero_mul, sub_eq_zero] at h
      exact h
    change g (f a) ∈ U
    apply hn
    refine ⟨_, Set.mem_singleton _, _, ⟨_, y.property, rfl⟩, ?_⟩
    change f w ^ n * f (y : A) = g (f a)
    apply (frobeniusEquiv B p).injective
    change (f w ^ n * f (y : A)) ^ p =
      (frobeniusEquiv B p) ((frobeniusEquiv B p).symm (f a))
    rw [RingEquiv.apply_symm_apply, mul_pow, ← hy', ← map_pow, ← map_pow, ← map_mul]
    exact congrArg f he
  let r := Completion.extensionHom (i.comp g)
    ((show Continuous i from Completion.continuous_coe _).comp hc)
  have hr : Continuous r := Completion.continuous_extension
  have he (x : B) : r (i x) = i (g x) := Completion.extensionHom_coe _ _ _
  have hL : LeftInverse r (frobenius (Completion B) p) := by
    intro x
    refine Completion.induction_on x (isClosed_eq (hr.comp (continuous_pow p))
      continuous_id) fun a ↦ ?_
    change r (i a ^ p) = i a
    rw [← map_pow, he]
    exact congrArg i ((frobeniusEquiv B p).symm_apply_apply a)
  have hR : RightInverse r (frobenius (Completion B) p) := by
    intro x
    refine Completion.induction_on x (isClosed_eq ((continuous_pow p).comp hr)
      continuous_id) fun a ↦ ?_
    change r (i a) ^ p = i a
    rw [he, ← map_pow]
    exact congrArg i ((frobeniusEquiv B p).apply_symm_apply a)
  have : PerfectRing (Completion B) p := ⟨hL.injective, hR.surjective⟩
  exact IsPerfectoidTateRing.of_perfectRing

end ScottishTwenty.Ordinary
end
