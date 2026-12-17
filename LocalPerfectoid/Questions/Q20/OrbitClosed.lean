module
public import LocalPerfectoid.Questions.Q20.CompletedAny

/-! # Descent for closed coefficient rings of orbit polynomials -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Polynomial Function MulSemiringAction TauCeti TauCeti.Huber TauCeti.Perfectoid Topology

variable {G A B D : Type} [Group G] [CommRing A] [CommRing B] [CommRing D]
    [MulSemiringAction G B] [MulSemiringAction G D] [TopologicalSpace D] [IsTopologicalRing D]
    [Fintype G] [Algebra A D]

private theorem continuous_orbit_coeff
    (hc : ∀ s, Continuous (MulSemiringAction.toRingHom G D s)) (n : ℕ) :
    Continuous (fun x : D ↦ (MulSemiringAction.charpoly G x).coeff n) := by
  classical
  simp only [MulSemiringAction.charpoly_eq]
  generalize (Finset.univ : Finset G) = T
  induction T using Finset.induction_on generalizing n with
  | empty => simp only [Finset.prod_empty]; exact continuous_const
  | @insert s T hs ih =>
    simp only [Finset.prod_insert hs, sub_mul, coeff_sub, coeff_C_mul]
    apply Continuous.sub _ ((hc s).mul (ih n))
    cases n with
    | zero => simp only [coeff_X_mul_zero]; exact continuous_const
    | succ n => simp only [coeff_X_mul]; exact ih n

variable [UniformSpace A] (i : B →+* D) (hi : DenseRange i)
    (hc : ∀ s, Continuous (MulSemiringAction.toRingHom G D s))
    (he : ∀ (s : G) (x : B), s • i x = i (s • x))
    (h : IsClosedEmbedding (algebraMap A D))
    (hf : ∀ x : B, (∀ g : G, g • x = x) → ∃ a : A, algebraMap A D a = i x)

include hi hc he h hf

/-- The source does not need to carry an action of the new coefficient ring. -/
theorem orbit_lifts (x : D) :
    MulSemiringAction.charpoly G x ∈ Polynomial.lifts (algebraMap A D) := by
  apply (lifts_iff_coeff_lifts _).mpr
  intro n
  refine hi.induction_on x (h.isClosed_range.preimage (continuous_orbit_coeff hc n)) ?_
  intro b
  have hmap : (MulSemiringAction.charpoly G b).map i = MulSemiringAction.charpoly G (i b) := by
    simp only [MulSemiringAction.charpoly_eq, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
      he]
  obtain ⟨a, ha⟩ := hf _ (smul_coeff_charpoly b n)
  refine ⟨a, ?_⟩
  rw [← hmap, coeff_map, ha]

theorem invariant_of_closed_swan [IsReduced D] (hs : SwanSeminormal A)
    (hr : ∀ (q : Ideal A) [q.IsPrime], PerfectField q.ResidueField) :
    Algebra.IsInvariant A D G := by
  have hQ := orbit_lifts i hi hc he h hf
  have : Algebra.IsIntegral A D := by
    constructor
    intro x
    obtain ⟨Q, hx, _, hm⟩ := lifts_and_natDegree_eq_and_monic (hQ x) (monic_charpoly G x)
    exact ⟨Q, hm, by rw [← eval_map, hx, eval_charpoly]⟩
  constructor
  intro x hx
  obtain ⟨Q, hx'⟩ := (mem_lifts _).mp (hQ x)
  apply Descent.geometric h.injective hs hr
  intro K _ _ f g hfg
  have h₁ := congrArg (Polynomial.map f) hx'
  rw [Polynomial.map_map, hfg, ← Polynomial.map_map, hx'] at h₁
  have hh := congrArg (Polynomial.eval (g x)) h₁
  simp only [MulSemiringAction.charpoly_eq, Polynomial.map_prod, Polynomial.map_sub, map_X,
    map_C, hx, eval_prod, eval_sub, eval_X, eval_C, sub_self] at hh
  obtain ⟨_, _, hzero⟩ := Finset.prod_eq_zero_iff.mp
    (hh.symm.trans (Finset.prod_eq_zero (Finset.mem_univ (1 : G)) rfl))
  exact (sub_eq_zero.mp hzero).symm

variable {p : ℕ} [hp : Fact p.Prime] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A]

include hp in
theorem invariant_of_closed_any [IsReduced D] : Algebra.IsInvariant A D G :=
  invariant_of_closed_swan i hi hc he h hf
    (Laurent.perfectoid_swan (p := p)) (Descent.perfect_residue p)

end ScottishTwenty.Solvable
end
