module
public import LocalPerfectoid.Questions.Q18.EighteenLevels
public import LocalPerfectoid.Questions.Q25.Varying

/-! # Strict test parameters at an original finite stage

Choose one extra power of divisibility in the perfectoid limit. This makes
the quotient after division by the required power topologically nilpotent,
a property which reflects at sufficiently late stages even for noninjective maps.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Varying
open ScottishEighteen Filter
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace

private theorem strict_small {B : Type} [CommRing B] [UniformSpace B]
    [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    [IsUniform B]
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidTateRing p B]
    (L : ℕ → Subring B) (hd : Dense (⋃ n, (L n : Set B))) :
    ∃ i, ∃ y ∈ L i, IsPseudoUniformizer y ∧
      ∃ z ∈ powerBoundedSubring B, (p : B) = y ^ (2 * p + 3) * z := by
  obtain ⟨W⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := B)
  let w := W.rootPB 2
  have hw : IsPseudoUniformizer (w : B) := by
    rw [show w = _ from rfl, W.coe_rootPB]
    exact W.isPseudoUniformizer_root _
  have hdv : w ^ (2 * p + 3) ∣ (p : powerBoundedSubring B) := by
    have hl : 2 * p + 3 ≤ p * p * p := by
      have h := hp.out.two_le
      nlinarith [Nat.mul_le_mul_right p h, Nat.mul_le_mul_right (p * p) h]
    refine (pow_dvd_pow w hl).trans ?_
    rw [pow_mul, pow_mul, show w ^ p = W.rootPB 1 from W.rootPB_succ_pow 1, W.rootPB_succ_pow 0]
    exact W.rootPB_pow_dvd 0
  obtain ⟨i, y, hyi, z, hz⟩ := approx_at_level L hd w (w ^ 2) (hw.isUnit.pow 2)
  have := IsUniform.isAdicComplete_span_singleton w hw
  have hj := IsAdicComplete.le_jacobson _ (Ideal.mem_span_singleton_self w)
  have hu := Ring.mem_jacobson_iff.mp hj z
  have hy : w * (w * z + 1) = y := by
    rw [mul_add, ← mul_assoc, ← sq, ← hz, mul_one, sub_add_cancel]
  have hass : Associated w y := ⟨hu.unit, hy⟩
  obtain ⟨r, hr⟩ := hass.pow_pow.dvd_iff_dvd_left.mp hdv
  refine ⟨i, y, hyi, ?_, r, r.property, congrArg Subtype.val hr⟩
  rw [← hy, Subring.coe_mul]
  refine isPseudoUniformizer_iff.mpr
    ⟨hw.isUnit.mul (hu.map (powerBoundedSubring B).subtype), ?_⟩
  rw [mul_comm]
  exact (mem_powerBoundedSubring.mp (w * z + 1).property).isTopologicallyNilpotent_mul
    hw.isTopologicallyNilpotent

variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, UniformSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (S : ∀ i, Pair (A i))
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)]
    (hc : ∀ i j h, Continuous (σ i j h))
    (hp : ∀ i j h, ∀ a ∈ (S i).plus, σ i j h a ∈ (S j).plus)
    {π : A 0} (hπ : IsPseudoUniformizer π)

/-- Reflection of topological nilpotence at a later stage. The witnessing
divisibility descends through the algebraic colimit after passing to a power. -/
theorem nilpotent_inclusion (i : ℕ) {a : A i}
    (ha : IsTopologicallyNilpotent (inclusion S σ hc hp hπ i a)) :
    ∃ j, ∃ h : i ≤ j, IsTopologicallyNilpotent (σ i j h a) := by
  have hn : IsTopologicallyNilpotent (level S σ hc hp hπ i a) := by
    have he : IsInducing (Completion.coeRingHom : Col S σ hc hp hπ →+* Limit S σ hc hp hπ) :=
      (Completion.isUniformInducing_coe _).isInducing
    apply he.tendsto_nhds_iff.mpr
    simp only [Function.comp_def, map_pow, map_zero]
    exact ha
  obtain ⟨n, hz, hn'⟩ := ((hn.eventually_mem
    ((basis S σ hc hp hπ).mem_of_mem (i := 1) trivial)).and (eventually_ne_atTop 0)).exists
  obtain ⟨b, hb⟩ := mem_awayNhd.mp hz
  rw [pow_one] at hb
  obtain ⟨s, c, hc', he⟩ := (lattice_iff S σ hc hp hπ _).mp b.property
  let j := max i s
  have hij : i ≤ j := le_max_left ..
  have hsj : s ≤ j := le_max_right ..
  have hm : level S σ hc hp hπ j ((σ i j hij a) ^ n) =
      level S σ hc hp hπ j (σ s j hsj c * σ 0 j (Nat.zero_le _) π) := by
    rw [map_pow, map_mul, compat, compat, compat, he, mul_comm]
    exact hb.symm
  obtain ⟨k, hjk, hk⟩ := ker S σ hc hp hπ j _ _ hm
  rw [map_pow, map_mul, DirectedSystem.map_map' σ, DirectedSystem.map_map' σ,
    DirectedSystem.map_map' σ] at hk
  refine ⟨k, hij.trans hjk, (isTopologicallyNilpotent_pow_iff hn').mp ?_⟩
  rw [hk]
  exact ((S k).isRingOfIntegralElements.isPowerBounded_of_mem
    (hp s k (hsj.trans hjk) c hc')).isTopologicallyNilpotent_mul
      (hπ.isTopologicallyNilpotent.map (hc 0 k (Nat.zero_le _)))

variable [∀ i, IsUniformAddGroup (A i)] [∀ i, CompleteSpace (A i)] [∀ i, T2Space (A i)]

/-- A unit in the completed tower coming from an original level is already
invertible at some original finite level, without injectivity into the completion. -/
theorem stage_unit (i : ℕ) {a : A i} (ha : IsUnit (inclusion S σ hc hp hπ i a)) :
    ∃ j, ∃ h : i ≤ j, IsUnit (σ i j h a) := by
  have ho : IsOpen {x : Limit S σ hc hp hπ |
      IsTopologicallyNilpotent (1 - inclusion S σ hc hp hπ i a * x)} :=
    isOpen_setOf_isTopologicallyNilpotent.preimage
      (continuous_const.sub (continuous_const.mul continuous_id))
  obtain ⟨x, hx, ht⟩ := (dense S σ hc hp hπ).exists_mem_open ho ⟨↑ha.unit⁻¹, by
    rw [Set.mem_ofPred_eq, ha.mul_val_inv, sub_self]; exact IsTopologicallyNilpotent.zero⟩
  obtain ⟨m, b, rfl⟩ := Set.mem_iUnion.mp hx
  let j := max i m
  have hij : i ≤ j := le_max_left ..
  have hmj : m ≤ j := le_max_right ..
  have hn : IsTopologicallyNilpotent
      (inclusion S σ hc hp hπ j (1 - σ i j hij a * σ m j hmj b)) := by
    rw [map_sub, map_one, map_mul, ← RingHom.comp_apply, ← RingHom.comp_apply
      (inclusion S σ hc hp hπ j) (σ m j hmj), compatible, compatible]
    exact ht
  obtain ⟨k, hjk, hk⟩ := nilpotent_inclusion S σ hc hp hπ j hn
  have hu := hk.isUnit_one_sub
  rw [map_sub, map_one, map_mul, sub_sub_cancel, DirectedSystem.map_map' σ] at hu
  exact ⟨k, hij.trans hjk, ((Commute.all _ _).isUnit_mul_iff.mp hu).1⟩

/-- A sufficiently small parameter can always be taken at an original
finite stage of a perfectoid completed tower. -/
theorem exists_stage_parameter (p : ℕ) [Fact p.Prime]
    [IsPerfectoidTateRing p (Limit S σ hc hp hπ)] :
    ∃ n, ∃ v : A n, IsPseudoUniformizer v ∧
      ∃ e ∈ (S n).plus, (p : A n) = v ^ (2 * p + 2) * e := by
  obtain ⟨i, _, ⟨a, rfl⟩, ha, z, hz, he⟩ := strict_small p
    (fun i ↦ (inclusion S σ hc hp hπ i).range) (dense S σ hc hp hπ)
  obtain ⟨j, h, hu⟩ := stage_unit S σ hc hp hπ i ha.isUnit
  let v := σ i j h a
  let e : A j := (p : A j) * (↑hu.unit⁻¹ : A j) ^ (2 * p + 2)
  have hv : inclusion S σ hc hp hπ j v = inclusion S σ hc hp hπ i a :=
    DFunLike.congr_fun (compatible S σ hc hp hπ i j h) a
  have hpe : (p : A j) = v ^ (2 * p + 2) * e := by
    unfold e v
    rw [mul_left_comm, ← mul_pow, hu.mul_val_inv, one_pow, mul_one]
  have hen : IsTopologicallyNilpotent (inclusion S σ hc hp hπ j e) := by
    have hx := congrArg (inclusion S σ hc hp hπ j) hpe
    rw [map_natCast, map_mul, map_pow, hv, he, pow_succ, mul_assoc] at hx
    rw [← (ha.isUnit.pow _).mul_left_cancel hx]
    rw [mul_comm]
    exact (mem_powerBoundedSubring.mp hz).isTopologicallyNilpotent_mul ha.isTopologicallyNilpotent
  have hvn : IsTopologicallyNilpotent (inclusion S σ hc hp hπ j v) := by
    rw [hv]
    exact ha.isTopologicallyNilpotent
  obtain ⟨k, hjk, hk⟩ := nilpotent_inclusion S σ hc hp hπ j hvn
  obtain ⟨m, hjm, hm⟩ := nilpotent_inclusion S σ hc hp hπ j hen
  let n := max k m
  have hkn : k ≤ n := le_max_left ..
  have hmn : m ≤ n := le_max_right ..
  have hv' := hk.map (hc k n hkn)
  have he' := hm.map (hc m n hmn)
  rw [DirectedSystem.map_map' σ] at hv' he'
  have hjn := hjk.trans hkn
  refine ⟨n, σ j n hjn v, isPseudoUniformizer_iff.mpr ⟨hu.map _, hv'⟩,
    σ j n hjn e, (S n).isRingOfIntegralElements.mem_of_isTopologicallyNilpotent he', ?_⟩
  simpa only [map_natCast, map_mul, map_pow] using congrArg (σ j n hjn) hpe

end ScottishTwentyFive.Eventual.Varying
