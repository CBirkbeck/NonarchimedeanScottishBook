module

public import LocalPerfectoid.Questions.Q18.EighteenCriterion
public import LocalPerfectoid.Questions.Q18.EighteenLevels

@[expose] public section
namespace ScottishEighteen
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter
noncomputable section

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [IsTateRing B] [T2Space B] [CompleteSpace B] [IsUniform B]
variable (p : ℕ) [hp : Fact p.Prime] (L : ℕ → Subring B)

/-- Trace test using a single auxiliary polynomial with data at a finite
level. The displayed copies π' and a' keep the definition independent
of any witnesses for inclusions between the levels. -/
def LevelTraces (n : ℕ) (π : B) : Prop :=
  ∀ i ≥ n, ∀ a ∈ L i, a ∈ powerBoundedSubring B →
    ∃ j ≥ i, ∃ π' a' : L j, (π':B) = π ∧ (a':B) = a ∧
      HasTrace p (integers (L j)) π' a'

omit [Fact p.Prime] in
theorem small_jacobson {A : Subring B} (hc : IsClosed (A : Set B)) {π : B}
    (h : Small p A π) :
    ∀ r ∈ integers A, ∃ v ∈ integers A, ((⟨π,h.1⟩ : A)*r + 1)*v = 1 := by
  intro r hr
  let w : powerBoundedSubring B := ⟨π,h.mem_pb⟩
  let b : powerBoundedSubring B := ⟨r,hr⟩
  have := IsUniform.isAdicComplete_span_singleton w h.isPU
  have hu := Ring.mem_jacobson_iff.mp
    (IsAdicComplete.le_jacobson _ (Ideal.mem_span_singleton_self w)) b
  let v : powerBoundedSubring B := ↑hu.unit⁻¹
  have hv : (π*(r:B)+1)*(v:B) = 1 := congrArg Subtype.val hu.mul_val_inv
  have hvm : (v:B) ∈ A := by
    let t : B := -((r:B)*π)
    have ht : t ∈ A := A.neg_mem (A.mul_mem r.property h.1)
    have h0 : Tendsto (fun n : ℕ ↦ t^n) atTop (𝓝 0) :=
      ((mem_powerBoundedSubring.mp b.property).isTopologicallyNilpotent_mul
        h.isPU.isTopologicallyNilpotent).neg
    have h1 : Tendsto (fun n : ℕ ↦ (1 - t^n)*(v:B)) atTop (𝓝 (v:B)) := by
      simpa using ((tendsto_const_nhds (x := (1:B))).sub h0).mul_const (v:B)
    refine hc.mem_of_tendsto h1 (.of_forall fun n ↦ ?_)
    change (1 - t^n)*(v:B) ∈ A
    rw [← geom_sum_mul_neg, mul_assoc, show 1-t = π*(r:B)+1 by unfold t; ring,hv,mul_one]
    exact A.sum_mem fun k _ ↦ A.pow_mem ht k
  exact ⟨⟨_,hvm⟩,v.property,Subtype.ext hv⟩

variable (hL : Monotone L) (hc : ∀ n, IsClosed (L n : Set B))
  (hd : Dense (⋃ n, (L n : Set B)))

include hL hc hd in
theorem traces_of_perfectoid [IsPerfectoidTateRing p B] {n : ℕ} {π : B}
    (h : Small p (L n) π) : LevelTraces p L n π := by
  have hr := roots_at_levels p L hL hd h (k := 2*p+2) le_rfl
  intro i hi a ha hba
  obtain ⟨j,hj,b,hb,hbb,d₁,hd₁,hbd₁,h₁⟩ := hr i hi a ha hba
  obtain ⟨k,hk,c,hc',hbc,d₂,hd₂,hbd₂,h₂⟩ := hr j (hi.trans hj) b hb hbb
  have hi' := hj.trans hk
  have h' := h.mono (hL (hi.trans hi'))
  obtain ⟨v,hv,hve⟩ := h'.2.2.1
  obtain ⟨e,he,hbe,hpe⟩ := h'.2.2.2
  refine ⟨k,hi',⟨π,h'.1⟩,⟨a,hL hi' ha⟩,rfl,rfl,?_⟩
  exact trace_of_two_roots p (integers (L k)) (e := ⟨e,he⟩)
    (b := ⟨b,hL hk hb⟩) (c := ⟨c,hc'⟩) (d₁ := ⟨d₁,hL hk hd₁⟩) (d₂ := ⟨d₂,hd₂⟩)
    h'.mem_pb (IsUnit.of_mul_eq_one ⟨v,hv⟩ (Subtype.ext hve)) hbe (Subtype.ext hpe)
    (small_jacobson p (hc k) h') hba hbb hbc hbd₁ hbd₂ (Subtype.ext h₁) (Subtype.ext h₂)

include hL hc hd in
omit [CompleteSpace B] [IsUniformAddGroup B] in
theorem roots_of_traces (hpB : IsUnit (p:B) ∨ (p:B) = 0)
    {n : ℕ} {π : B} (h : Small p (L n) π)
    (ht : LevelTraces p L n π) : LevelRoots p L n π p := by
  have hlate : ∃ m, ∀ j ≥ m, IsUnit (p : L j) ∨ (p : L j) = 0 := by
    rcases hpB with hu|hz
    · obtain ⟨m,_,v,hv,hve⟩ := inverse_at_level L hL hc hd (natCast_mem (L 0) p) hu
      exact ⟨m,fun j hj ↦ .inl (IsUnit.of_mul_eq_one
        (⟨v,hL hj hv⟩ : L j) (Subtype.ext hve))⟩
    · exact ⟨0,fun _ _ ↦ .inr (Subtype.ext hz)⟩
  obtain ⟨m,hm⟩ := hlate
  intro i hi a ha hba
  obtain ⟨j,hj,t,z,htπ,hza,htr⟩ := ht (max i m) (hi.trans (le_max_left ..)) a
    (hL (le_max_left ..) ha) hba
  have hij : i ≤ j := le_trans (le_max_left ..) hj
  have h' := h.mono (hL (hi.trans hij))
  obtain ⟨v,hv,hve⟩ := h'.2.2.1
  obtain ⟨e,he,hbe,hpe⟩ := h'.2.2.2
  have : IsReduced B := IsUniform.isReduced
  have : IsReduced (L j) := isReduced_of_injective (L j).subtype Subtype.val_injective
  have hbt : t ∈ integers (L j) := by
    change (t:B) ∈ powerBoundedSubring B
    rw [htπ]
    exact h'.mem_pb
  have hub : IsUnit t := IsUnit.of_mul_eq_one ⟨v,hv⟩ (Subtype.ext (by
    change (t:B)*v = 1
    rw [htπ,hve]))
  have hp' : (p : L j) = t^(2*p+2) * ⟨e,he⟩ := Subtype.ext (by
    change (p:B) = (t:B)^(2*p+2) * e
    rw [htπ,hpe])
  have hbz : z ∈ integers (L j) := by
    change (z:B) ∈ powerBoundedSubring B
    rwa [hza]
  obtain ⟨b,hb,c,hc',heq⟩ := trace_to_root p (integers (L j))
    (hm j ((le_max_right ..).trans hj)) (integers_integrallyClosed _)
    hbt hub hbe hp' hbz htr
  refine ⟨j,hij,b,b.property,hb,c,c.property,hc',?_⟩
  rw [← htπ, ← hza]
  exact congrArg Subtype.val heq

include hL hc hd in
/-- A finite-level trace test for the spectral completion of an affinoid tower.
No hypothesis on monodromy, the Sen operator or smoothness is required. -/
theorem perfectoid_iff_traces (hpB : IsUnit (p:B) ∨ (p:B) = 0) :
    IsPerfectoidTateRing p B ↔ ∃ n π, Small p (L n) π ∧ LevelTraces p L n π := by
  constructor
  · intro _
    obtain ⟨n,π,h⟩ := exists_small p L hL hc hd
    exact ⟨n,π,h,traces_of_perfectoid p L hL hc hd h⟩
  · rintro ⟨n,π,h,htr⟩
    exact perfectoid_of_levelRoots p L hL hd h (roots_of_traces p L hL hc hd hpB h htr)

end
end ScottishEighteen
