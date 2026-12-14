module

public import LocalPerfectoid.Questions.Q32.NilLocalizationBasic
public import LocalPerfectoid.Questions.Q32.AnalyticTranslationSummand
import Mathlib.RingTheory.Localization.Algebra

/-!
# Continuous coordinates after localization

The localized coefficient maps send a common scaled ring of definition
into the ring of definition downstairs.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.SplitNil
open TauCeti TauCeti.Huber TauCeti.Localization Topology Pointwise UniformSpace Filter

variable {A D S R : Type*} [CommRing A] [CommRing D] [CommRing S] [CommRing R]
    [Algebra A S] [Algebra D R] (e : A →+* D)
    (r : D →+ A) (hl : ∀ a b, r (e a * b) = a * r b)
    (s : A) [IsLocalization.Away s S] [IsLocalization.Away (e s) R]
    (j : S →+* R) (hj : ∀ a, j (algebraMap A S a) = algebraMap D R (e a))
    [TopologicalSpace A] [IsTopologicalRing A] [TopologicalSpace D] [IsTopologicalRing D]

omit [IsTopologicalRing A] [IsTopologicalRing D] in
include hl hj in
theorem bounded_coords (he : Continuous e) (hr : Continuous r)
    (P : PairOfDefinition A) (Q : PairOfDefinition D)
    (T : Finset A) (M : Finset D) (hM : (M : Set D) = e '' (T : Set A))
    (w : A) (hw : IsPseudoUniformizer w) :
    ∃ l : R →+ S, (∀ b, l (algebraMap D R b) = algebraMap A S (r b)) ∧
      (∀ x y, l (j x * y) = x * l y) ∧
      ∃ n : ℕ, ∀ x : R, x ∈ Q.locSubring M (e s) R →
      algebraMap A S w ^ n * l x ∈ P.locSubring T s S := by
  obtain ⟨l,lc,ll⟩ := Summand.exists_localized e r hl s j hj
  have hN : r ⁻¹' (P.ringOfDefinition : Set A) ∈ 𝓝 (0:D) :=
    hr.continuousAt.preimage_mem_nhds (by
      rw [map_zero]
      exact P.isOpen_ringOfDefinition.mem_nhds P.ringOfDefinition.zero_mem)
  obtain ⟨n,hn⟩ := Q.isBounded_ringOfDefinition.exists_pow_mul_subset
    (hw.map he).isTopologicallyNilpotent hN
  let W := P.locSubring T s S
  let U := Set.range (fun f : (M : Set D) => (divBy (f : D) (e s) : R))
  have hu : Submonoid.closure U ≤ (W.map j).toSubmonoid := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨⟨d,hd⟩,rfl⟩
    rw [hM] at hd
    obtain ⟨a,ha,rfl⟩ := hd
    exact ⟨divBy a s, P.divBy_mem_locSubring T s S ha, Summand.map_divBy e s j hj a⟩
  refine ⟨l,lc,ll,n, fun x hx => ?_⟩
  have hy : x ∈ Submodule.span Q.ringOfDefinition (Submonoid.closure U : Set R) := by
    rw [← Algebra.adjoin_eq_span]
    rwa [Q.locSubring_eq_adjoin] at hx
  suffices ∀ b : Q.ringOfDefinition, algebraMap A S w ^ n *
      l (algebraMap D R b.val * x) ∈ W by
    simpa only [Subring.coe_one, map_one, one_mul]
      using this 1
  clear hx
  induction hy using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    intro b
    rw [mul_add, map_add, mul_add]
    exact W.add_mem (hx b) (hy b)
  | smul a x _ hx =>
    intro b
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply Q.ringOfDefinition D R,
      Algebra.algebraMap_ofSubsemiring_apply, ← mul_assoc, ← map_mul]
    exact hx (b*a)
  | mem μ hμ =>
    intro b
    obtain ⟨a,ha,rfl⟩ := hu hμ
    rw [mul_comm _ (j a), ll, lc, mul_left_comm, ← map_pow, ← map_mul]
    apply W.mul_mem ha
    apply P.algebraMap_mem_locSubring
    rw [← hl, map_pow]
    exact hn (Set.mul_mem_mul rfl b.property)


include hl hj in
theorem continuous_coords [IsTateRing A]
    (he : Continuous e) (hr : Continuous r)
    (P : PairOfDefinition A) (Q : PairOfDefinition D)
    (T : Finset A) (M : Finset D) (hM : (M : Set D) = e '' (T : Set A))
    (ha : P.HasDenominatorPower T s S) (hd : Q.HasDenominatorPower M (e s) R) :
    letI := P.locUniformSpace T s S ha
    letI := Q.locUniformSpace M (e s) R hd
    ∃ l : R →+ S, (∀ b, l (algebraMap D R b) = algebraMap A S (r b)) ∧
      (∀ x y, l (j x * y) = x * l y) ∧ Continuous l := by
  let := P.locUniformSpace T s S ha
  let := Q.locUniformSpace M (e s) R hd
  have := P.isTopologicalRing_locUniformSpace T s S ha
  have := Q.isTopologicalRing_locUniformSpace M (e s) R hd
  obtain ⟨w,hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨l,lc,ll,n,hn⟩ := bounded_coords e r hl s j hj he hr P Q T M hM w hw
  have hb : IsBounded (P.locSubring T s S : Set S) := by
    rw [P.locUniformSpace_toTopologicalSpace]
    exact P.isBounded_locSubring _ _ _ ha
  have ho : IsOpen (Q.locSubring M (e s) R : Set R) := by
    rw [Q.locUniformSpace_toTopologicalSpace]
    exact Q.isOpen_locSubring _ _ _ hd
  have hc : Continuous (algebraMap A S) := by
    rw [P.locUniformSpace_toTopologicalSpace]
    exact P.continuous_algebraMap_locTopology _ _ _ ha
  refine ⟨l,lc,ll,continuous_of_continuousAt_zero l ?_⟩
  rw [ContinuousAt, map_zero]
  apply tendsto_def.mpr
  intro U hU
  obtain ⟨m,hm⟩ := hb.exists_pow_mul_subset (hw.map hc).isTopologicallyNilpotent hU
  let v := ((hw.map hc).isUnit.unit)^(m+n)
  have hh : IsOpen ((fun y => j ↑v⁻¹ * y) ⁻¹' (Q.locSubring M (e s) R : Set R)) :=
    ho.preimage (by fun_prop)
  filter_upwards [hh.mem_nhds (show (0 : R) ∈ _ from by
    simp only [Set.mem_preimage, mul_zero]; exact zero_mem _)] with y hy
  have h := hm (Set.mul_mem_mul rfl (hn _ hy))
  rw [← mul_assoc, ← pow_add, ← ll, ← mul_assoc, ← map_mul] at h
  change l (j ((v:S) * ↑v⁻¹) * y) ∈ U at h
  simpa using h

end LocalPerfectoid.ScottishBook.SplitNil
