module
public import LocalPerfectoid.Questions.Q20.PrimeOrbit
public import LocalPerfectoid.Questions.Q20.PrimeDifference
public import LocalPerfectoid.Questions.Q03.InvariantRoots

/-! # Perfectoidness of the uniform completion passes to finite invariants -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology
open LocalPerfectoid.ScottishBook.InvariantRoots

variable {p : ℕ} [hp : Fact p.Prime] {A D : Type}
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing D] [Algebra A D] [Algebra.IsIntegral A D]
    (G : Type) [Group G] [Finite G] [MulSemiringAction G D] [SMulCommClass G A D]

local notation "S" => powerBoundedSubring A
local notation "T" => plus A D
local notation "C" => FixedPoints.subalgebra A D G

/-- Perfectoidness of the uniform completion descends to the fixed algebra
before completion. The action may have wild order, and neither the original
algebra nor its fixed algebra has to be reduced. -/
theorem fixed_completion {w : S} {hw : IsPseudoUniformizer (w : A)}
    (h : PerfectoidCompletion D w p hw) : PerfectoidCompletion C w p hw := by
  let _ := Fintype.ofFinite G
  let _ := Separation.latticeAction G A D
  obtain ⟨v⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  let k := multiplicity p (Fintype.card G)
  let u := v.rootPB (k + 1)
  let t := parameter D u ^ p
  let n := p ^ (k + 1)
  have hn : n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hu : IsPseudoUniformizer (u : A) := by
    unfold u; rw [v.coe_rootPB]
    exact v.isPseudoUniformizer_root _
  have hu' : IsUnit ((u ^ p : S) : A) := by rw [Subring.coe_pow]; exact hu.isUnit.pow p
  have ht : t ^ n = parameter D (v.rootPB 0) ^ p := by
    unfold t n parameter u
    rw [pow_right_comm, ← map_pow, v.rootPB_pow]
  have hd : t ^ n ∣ (p : T) := by
    rw [ht]
    simpa only [parameter, map_natCast, map_pow] using
      map_dvd (algebraMap (S) (T)) (v.rootPB_pow_dvd 0)
  have htp := (dvd_pow_self t hn).trans hd
  apply completion_of_surjective _ w hw u hu (v.rootPB_pow_dvd _)
  intro x
  let x' := plusMap (A := A) (B := D) G x
  obtain ⟨y, hy⟩ := deep_roots ((completion_iff_roots w hw (v.rootPB 0)
    (by rw [v.coe_rootPB]; exact v.isPseudoUniformizer_root 0)
    (v.rootPB_pow_dvd 0)).mp h) x' (k + 1)
  rw [← ht] at hy
  have hgy (g : G) : t ∣ g • y - y := by
    have huT : IsUnit (algebraMap (T) D t) := (hu.isUnit.map (algebraMap A D)).pow p
    apply (IsIntegrallyClosedIn.pow_dvd_pow_iff hn huT).mp
    let f := Tame.action (MulSemiringAction.toAlgHom A D g)
    have he : f x' = x' := Subtype.ext (x.val.property g)
    have hg := map_dvd f hy
    rw [map_sub, map_pow f t, map_pow f y, he] at hg
    have hf : f t = t := by unfold t parameter; rw [map_pow, AlgHom.commutes]
    rw [hf] at hg
    have hh : t ^ n ∣ (g • y) ^ n - y ^ n := by
      have hsub := dvd_sub hy hg
      rw [sub_sub_sub_cancel_left] at hsub
      exact hsub
    obtain ⟨r, hr⟩ := (Commute.all (g • y - y) y).exists_add_pow_prime_pow_eq hp.out (k + 1)
    rw [sub_add_cancel] at hr
    unfold n at hh ⊢
    rwa [hr, add_right_comm, add_sub_cancel_right, mul_assoc, mul_assoc,
      dvd_add_left (hd.trans (dvd_mul_right _ _))] at hh
  obtain ⟨z, hz, hz'⟩ := invariant_approximation p G t y htp hgy
  obtain ⟨c, hc⟩ := plusMap_mem G z (fun g ↦ congrArg Subtype.val (hz g))
  refine ⟨c, ?_⟩
  rw [parameter, ← map_pow]
  apply plusMap_dvd G (u ^ p) hu'
  rw [map_sub, map_pow, hc, parameter, map_pow]
  rw [pow_succ, pow_mul] at hy
  change t ∣ x' - z ^ p
  simpa only [k, sub_add_sub_cancel] using
    dvd_add ((dvd_pow_self t hn).trans hy) (hz'.trans (sub_dvd_pow_sub_pow _ z p))

end ScottishTwenty.Solvable
end
