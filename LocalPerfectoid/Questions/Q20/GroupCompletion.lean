module
public import LocalPerfectoid.Questions.Q20.Geometric
public import LocalPerfectoid.Questions.Q20.EnvelopeTopology
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.Invariant.Basic

/-! # Invariants on a dense extension without division by the group order -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordered
open Polynomial Function Topology TauCeti TauCeti.Huber

variable {A R P : Type} [CommRing A] [CommRing R] [CommRing P] [Algebra A R] [Algebra A P]
    [TopologicalSpace A] [TopologicalSpace P] [IsTopologicalRing P]
    (G : Type) [Group G] [Fintype G]

omit [Group G] [Fintype G] in
private lemma continuous_coeff (v : G → P →+* P) (hv : ∀ s, Continuous (v s))
    (T : Finset G) (n : ℕ) :
    Continuous (fun x : P ↦ (∏ s ∈ T, (X - C (v s x))).coeff n) := by
  classical
  induction T using Finset.induction_on generalizing n with
  | empty => simp only [Finset.prod_empty]; exact continuous_const
  | @insert s T hs ih =>
    simp only [Finset.prod_insert hs, sub_mul, coeff_sub, coeff_C_mul]
    apply Continuous.sub _ ((hv s).mul (ih n))
    cases n with
    | zero => simp only [coeff_X_mul_zero]; exact continuous_const
    | succ n => simp only [coeff_X_mul]; exact ih n

variable [MulSemiringAction G R] [SMulCommClass G A R] [Algebra.IsInvariant A R G]
    (i : R →+* P) (hi : DenseRange i)
    (hA : ∀ a, i (algebraMap A R a) = algebraMap A P a)
    (v : G → P →+* P) (hv : ∀ s, Continuous (v s)) (he : ∀ s x, v s (i x) = i (s • x))

include hi hA hv he in
omit [TopologicalSpace A] [SMulCommClass G A R] in
private theorem orbit_polynomial (hc : IsClosed (Set.range (algebraMap A P))) (x : P) :
    ∃ Q : A[X], Q.map (algebraMap A P) = ∏ s, (X - C (v s x)) := by
  apply (mem_lifts _).mp
  apply (lifts_iff_coeff_lifts _).mpr
  intro n
  let e := fun y : P ↦ (∏ s, (X - C (v s y))).coeff n
  have hcont : Continuous e := continuous_coeff G v hv _ _
  suffices h : Set.range i ⊆ e ⁻¹' Set.range (algebraMap A P) from
    closure_minimal h (hc.preimage hcont) (hi x)
  rintro _ ⟨z, rfl⟩
  let F : R[X] := ∏ s : G, (X - C (s • z))
  have hinv (t : G) : t • F.coeff n = F.coeff n := by
    let u := MulSemiringAction.toRingHom G R t
    have hu : F.map u = F := by
      unfold F
      rw [Polynomial.map_prod]
      simp only [Polynomial.map_sub, map_X, map_C]
      change (∏ s : G, (X - C (t • s • z))) = _
      simp only [← mul_smul]
      exact Equiv.prod_comp (Equiv.mulLeft t) (fun s ↦ X - C (s • z))
    change u (F.coeff n) = _
    rw [← coeff_map, hu]
  obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G) _ hinv
  refine ⟨a, ?_⟩
  have hh : F.map i = ∏ s, (X - C (v s (i z))) := by
    unfold F
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C, he]
  change algebraMap A P a = e (i z)
  unfold e
  rw [← hh, coeff_map, ← hA, ha]

include hi hA hv he in
theorem complete_action [T2Space P] [IsReduced P]
    (hs : SwanSeminormal A) (hf : ∀ (q : Ideal A) [q.IsPrime], PerfectField q.ResidueField)
    (hc : IsClosedEmbedding (algebraMap A P)) :
    ∃ (_ : MulSemiringAction G P), ContinuousConstSMul G P ∧
      SMulCommClass G A P ∧ Algebra.IsInvariant A P G ∧ ∀ (s : G) z, s • i z = i (s • z) := by
  have ho (z : P) : v 1 z = z := by
    refine congrFun (hi.equalizer (hv 1) continuous_id ?_) z
    funext x
    exact (he _ _).trans (congrArg i (one_smul G x))
  have hm (s t : G) (z : P) : v (s * t) z = v s (v t z) := by
    refine congrFun (hi.equalizer (hv (s * t)) ((hv s).comp (hv t)) ?_) z
    funext x
    change v (s * t) (i x) = v s (v t (i x))
    rw [he, he, he, mul_smul]
  let act : MulSemiringAction G P :=
    { smul s z := v s z
      one_smul := ho
      mul_smul := hm
      smul_zero s := map_zero (v s)
      smul_add s := map_add (v s)
      smul_one s := map_one (v s)
      smul_mul s := map_mul (v s) }
  have hpoly := orbit_polynomial G i hi hA v hv he hc.isClosed_range
  have : Algebra.IsIntegral A P := by
    constructor
    intro x
    obtain ⟨Q, hQ⟩ := hpoly x
    refine ⟨Q, monic_of_injective hc.injective (hQ.symm ▸ monic_prod_X_sub_C _ _), ?_⟩
    rw [← eval_map, hQ, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (by simp [ho])
  refine ⟨act, ⟨hv⟩, ⟨?_⟩, ⟨?_⟩, he⟩
  · intro s a z
    rw [Algebra.smul_def, Algebra.smul_def, ← hA]
    change v s _ = _ * v s z
    rw [map_mul, he, smul_algebraMap]
  · intro x hx
    obtain ⟨Q, hQ⟩ := hpoly x
    apply Descent.geometric hc.injective hs hf
    intro K _ _ f g hfg
    have hm (u : P →+* K) :
        Q.map (u.comp (algebraMap A P)) = ∏ _s : G, (X - C (u x)) := by
      rw [← Polynomial.map_map, hQ, Polynomial.map_prod]
      have hfix (s : G) : v s x = x := hx s
      simp only [Polynomial.map_sub, map_X, map_C, hfix]
    have heq := hm f
    rw [hfg, hm g] at heq
    have hzero : (∏ _s : G, (f x - g x)) = 0 := by
      have hh := congrArg (Polynomial.eval (f x)) heq
      simp only [eval_prod, eval_sub, eval_X, eval_C] at hh
      exact hh.trans (Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (sub_self _))
    obtain ⟨_, _, h⟩ := Finset.prod_eq_zero_iff.mp hzero
    exact sub_eq_zero.mp h

end ScottishTwenty.Ordered
end
