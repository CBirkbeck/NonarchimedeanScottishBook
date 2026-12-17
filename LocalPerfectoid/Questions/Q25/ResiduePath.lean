module

public import LocalPerfectoid.Questions.Q25.PathPowers
public import LocalPerfectoid.Questions.Q25.Paths
public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Completion

import TauCeti.RingTheory.Valuation.Continuous.Valued

/-! # Deep power approximation by one finite level at a perfectoid residue field -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Local

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
open Function Topology Filter

/-- Arbitrarily deep approximate roots with error already in p times
the ring of power-bounded elements. -/
theorem deep_mod_p {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p R] (m : ℕ)
    (a : powerBoundedSubring R) :
    ∃ b : powerBoundedSubring R, (p : powerBoundedSubring R) ∣ a - b ^ (p ^ m) := by
  induction m generalizing a with
  | zero => exact ⟨a, by simp⟩
  | succ m ih =>
    obtain ⟨x, hx⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) a
    obtain ⟨y, hy⟩ := ih x
    refine ⟨y, ?_⟩
    rw [pow_succ, pow_mul, ← sub_add_sub_cancel a (x ^ p)]
    exact dvd_add hx (hy.trans (sub_dvd_pow_sub_pow _ _ p))

variable {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]

/-- Quotients from any dense subset meet every nonempty open in the
completed residue field. The denominator can always be taken outside
the support of the valuation. -/
theorem dense_residue_quotients (v : spa (powerBoundedSubring B))
    {s : Set B} (hd : Dense s) {U : Set (residueFieldValuation v.val).Completion}
    (hU : IsOpen U) (hu : U.Nonempty) :
    ∃ b ∈ s, ∃ c ∈ s, residueFieldCompletionMap v.val c ≠ 0 ∧
      residueFieldCompletionMap v.val b / residueFieldCompletionMap v.val c ∈ U := by
  let g := residueFieldCompletionMap v.val
  have hg : Continuous g := continuous_residueFieldCompletionMap
    ((mem_spa_iff _ _).mp v.property).1
  obtain ⟨x, hx⟩ := UniformSpace.Completion.denseRange_coe.exists_mem_open hU hu
  obtain ⟨b, c, hc, hbc⟩ := IsFractionRing.div_surjective (B ⧸ v.val.supp)
    (WithVal.equiv (residueFieldValuation v.val) x)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  have he : algebraMap B (WithVal (residueFieldValuation v.val)) b /
      algebraMap B (WithVal (residueFieldValuation v.val)) c = x := by
    apply (WithVal.equiv (residueFieldValuation v.val)).injective
    rw [map_div₀, WithVal.algebraMap_right_apply, WithVal.algebraMap_right_apply]
    rw [IsScalarTower.algebraMap_eq B (B ⧸ v.val.supp) v.val.supp.ResidueField]
    exact hbc
  have hgc : g c ≠ 0 := by
    intro h
    apply nonZeroDivisors.ne_zero hc
    rw [Ideal.Quotient.eq_zero_iff_mem, ← ker_residueFieldCompletionMap]
    exact h
  have hgbc : g b / g c ∈ U := by
    rw [← he] at hx
    change UniformSpace.Completion.coeRingHom (_ / _) ∈ U at hx
    rw [map_div₀] at hx
    unfold g
    rw [residueFieldCompletionMap_apply, residueFieldCompletionMap_apply]
    exact hx
  have hvc : ContinuousAt (fun z : B × B ↦ g z.2) (b, c) :=
    (hg.comp continuous_snd).continuousAt
  have hv : ContinuousAt (fun z : B × B ↦ g z.1 / g z.2) (b, c) :=
    ((hg.comp continuous_fst).continuousAt).div hvc hgc
  have hV : {z : B × B | g z.2 ≠ 0 ∧ g z.1 / g z.2 ∈ U} ∈ 𝓝 (b, c) :=
    inter_mem (hvc.preimage_mem_nhds (isOpen_ne.mem_nhds hgc))
      (hv.preimage_mem_nhds (hU.mem_nhds hgbc))
  obtain ⟨V, hV', ho, hmem⟩ := mem_nhds_iff.mp hV
  obtain ⟨⟨b', c'⟩, ⟨hb', hc'⟩, hz⟩ := (hd.prod hd).exists_mem_open ho ⟨_, hmem⟩
  exact ⟨b', hb', c', hc', hV' hz⟩

/-- Deep roots in a perfectoid completed residue field can be approximated
by a quotient of elements of any dense subset of the original ring.
The error estimate uses the original valuation, including in higher rank. -/
theorem residue_ratio {s : Set B} (hd : Dense s) (p : ℕ) [Fact p.Prime]
    (v : spa (powerBoundedSubring B))
    (hv : letI := (isAnalyticPoint_of_isTateRing v.val).isTateRing_residueFieldCompletion
            ((mem_spa_iff _ _).mp v.property).1
          IsPerfectoidTateRing p (residueFieldValuation v.val).Completion)
    (a : powerBoundedSubring B) (m : ℕ) :
    ∃ b ∈ s, ∃ c ∈ s,
      v.val.valuation (a.val * c ^ (p ^ m) - b ^ (p ^ m)) < v.val.valuation (c ^ (p ^ m)) := by
  let H := (residueFieldValuation v.val).Completion
  let g := residueFieldCompletionMap v.val
  have hc := ((mem_spa_iff _ _).mp v.property).1
  let _ := (isAnalyticPoint_of_isTateRing v.val).isTateRing_residueFieldCompletion hc
  have : IsPerfectoidTateRing p H := hv
  have hg : Continuous g := continuous_residueFieldCompletionMap hc
  have hpb : g a ∈ powerBoundedSubring H := ScottishTwentyOne.Tilde.plus hg a.val a.property
  obtain ⟨u, w, hw⟩ := deep_mod_p p m (⟨g a, hpb⟩ : powerBoundedSubring H)
  have hu : IsTopologicallyNilpotent (g a - (u : H) ^ (p ^ m)) := by
    have he := congrArg (powerBoundedSubring H).subtype hw
    change g a - (u : H) ^ (p ^ m) = _ at he
    rw [he, map_mul, map_natCast, mul_comm]
    exact (mem_powerBoundedSubring.mp w.property).isTopologicallyNilpotent_mul
      (IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p)
  let U : Set H := {z | IsTopologicallyNilpotent (g a - z ^ (p ^ m))}
  have hU : IsOpen U :=
    isOpen_setOf_isTopologicallyNilpotent.preimage
      (show Continuous (fun z : H ↦ g a - z ^ (p ^ m)) by fun_prop)
  obtain ⟨b, hb, c, hc', hc₀, hbc⟩ := dense_residue_quotients v hd hU ⟨u, hu⟩
  refine ⟨b, hb, c, hc', ?_⟩
  change IsTopologicallyNilpotent (g a - (g b / g c) ^ (p ^ m)) at hbc
  have hlt := Valued.isContinuous_v.lt_one_of_isTopologicallyNilpotent hbc
  have hpos : 0 < Valued.v (g c ^ (p ^ m)) :=
    (Valued.v (R := H)).pos_iff.mpr (pow_ne_zero _ hc₀)
  have hh := mul_lt_mul_of_pos_right hlt hpos
  rw [one_mul, ← map_mul, sub_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hc₀),
    ← map_pow, ← map_pow, ← map_mul g, ← map_sub g] at hh
  rw [← valued_residueFieldCompletionMap, ← valued_residueFieldCompletionMap]
  exact hh

section Tower

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [IsTateRing A]

theorem residue_approx (f : A →+* A) (ι : ℕ → A →+* B) (hc : ∀ i, Continuous (ι i))
    (ht : ∀ i j (h : i ≤ j), (ι j).comp (step f i j h) = ι i)
    (hd : Dense (⋃ i, Set.range (ι i))) (p : ℕ) [Fact p.Prime]
    (v : spa (powerBoundedSubring B))
    (hv : letI := (isAnalyticPoint_of_isTateRing v.val).isTateRing_residueFieldCompletion
            ((mem_spa_iff _ _).mp v.property).1
          IsPerfectoidTateRing p (residueFieldValuation v.val).Completion)
    (x : Isometric.compatible f) (hx : ∀ i, (x.val i).val = comap (ι i) v.val)
    (a : powerBoundedSubring A) (m : ℕ) :
    ∃ n : ℕ, ∃ b c : A, (x.val n).val.valuation ((f ^ n) a.val * c ^ (p ^ m) - b ^ (p ^ m)) <
      (x.val n).val.valuation (c ^ (p ^ m)) := by
  let a' : powerBoundedSubring B :=
    ⟨ι 0 a.val, ScottishTwentyOne.Tilde.plus (hc 0) _ a.property⟩
  obtain ⟨b, hb, c, hc', h⟩ := residue_ratio hd p v hv a' m
  obtain ⟨i, u, rfl⟩ := Set.mem_iUnion.mp hb
  obtain ⟨j, w, rfl⟩ := Set.mem_iUnion.mp hc'
  let n := max i j
  have hi : i ≤ n := le_max_left _ _
  have hj : j ≤ n := le_max_right _ _
  have H (k : ℕ) (hk : k ≤ n) (y : A) : ι n (step f k n hk y) = ι k y :=
    DFunLike.congr_fun (ht k n hk) y
  have H₀ : ι n ((f ^ n) a.val) = a'.val := by
    simpa only [step, Nat.sub_zero, a'] using H 0 (Nat.zero_le n) a.val
  refine ⟨n, step f i n hi u, step f j n hj w, ?_⟩
  rw [hx, valuation_lt_iff, comap_vlt, ← valuation_lt_iff, map_sub, map_mul, H₀,
    map_pow, map_pow, H, H]
  exact h

end Tower

section Affinoid

open ScottishEighteen ScottishTwentyFive.Affinoid

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [IsReduced A] [IsTateRing A]
    (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (hf : f.Finite) (hi : Injective f)
    {π : A} (hπ : IsPseudoUniformizer π) (p : ℕ) [Fact p.Prime]

/-- Perfectoidness of the completed residue fields of the canonical
analytic limit implies the finite-level power approximation condition. -/
theorem pathPowers_of_residues
    (H : ∀ v : spa (powerBoundedSubring (Limit hA f hf hi hπ)),
      letI := (isAnalyticPoint_of_isTateRing v.val).isTateRing_residueFieldCompletion
        ((mem_spa_iff _ _).mp v.property).1
      IsPerfectoidTateRing p (residueFieldValuation v.val).Completion) :
    PathPowers f.toRingHom p := by
  intro x a m
  obtain ⟨E, hE⟩ := paths hA f hf hi hπ
  obtain ⟨v, rfl⟩ := E.surjective x
  let t := step f.toRingHom
  let e := embedding hA f hf hi
  let ι := Analytic.inclusion (A := fun _ ↦ A) t e hπ
  have P := presentation hA f hf hi hπ
  exact residue_approx f.toRingHom ι P.continuous (Analytic.compatible (A := fun _ ↦ A) t e hπ)
    P.dense p v (H v) (E v) (hE v) a m

end Affinoid

end ScottishTwentyFive.Eventual.Local
end
