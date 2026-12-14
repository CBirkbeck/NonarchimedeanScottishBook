module
public import LocalPerfectoid.Questions.Q05.FiveNegative
public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.WittVector.Teichmuller

@[expose] public section
namespace ScottishFive
open Polynomial
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : Type*} [CommRing K] [IsDomain K]
  [CharP K p] [PerfectRing K p]

/-- The Witt chart detects all residue classes simultaneously. It suffices to
look at the additive coefficient of each exceptional branch after evaluating
the main polynomial variable at the matching Teichmüller representative. -/
theorem five_negative_witt (F : ℕ → ℤ[X]) (hf : ∀ i, F i ≠ 0)
    (t : ℕ → K) (ht : ∀ i, aeval (t i) (F i) = 0) :
    ¬Controlled p (negativeChart F p (WittVector.teichmuller p t)) := by
  have : CharP (ℕ → K) p := ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff K p]
    exact ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩⟩
  have : PerfectRing (ℕ → K) p :=
    ⟨(PerfectRing.bijective_frobenius (R := K) (p := p)).comp_left⟩
  let d (i j : ℕ) : K := if j = i then 1 else 0
  let π (i : ℕ) := Pi.evalRingHom (fun _ : ℕ => K) i
  let e (i : ℕ) := WittVector.teichmuller p (d i)
  have hn : ¬ IsUnit (p : WittVector p K) := by
    intro h
    have hu := h.map WittVector.constantCoeff
    rw [map_natCast, CharP.cast_eq_zero] at hu
    exact not_isUnit_zero hu
  refine five_negative F p (WittVector.p_ne_zero p K) hn hf _ e ?_ ?_
    (fun i => WittVector.map (π i)) ?_
  · intro i
    apply IsIdempotentElem.map
    unfold IsIdempotentElem
    funext j
    by_cases h : j = i <;> simp [d, h]
  · intro i
    rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_iff_coeff_zero_eq_zero,
      ← WittVector.constantCoeff_apply, map_mul]
    let f : WittVector p (ℕ → K) →ₐ[ℤ] (ℕ → K) :=
      WittVector.constantCoeff.toIntAlgHom
    change d i * f (aeval (WittVector.teichmuller p t) (F i)) = 0
    rw [← aeval_algHom_apply]
    change d i * aeval t (F i) = 0
    funext j
    rw [Pi.mul_apply]
    by_cases h : j = i
    · subst j
      change d i i * (π i).toIntAlgHom (aeval t (F i)) = 0
      rw [← aeval_algHom_apply]
      change d i i * aeval (t i) (F i) = 0
      rw [ht, mul_zero]
    · simp [d, h]
  · intro i
    simp [e, WittVector.map_teichmuller, π, d]

end
end ScottishFive
