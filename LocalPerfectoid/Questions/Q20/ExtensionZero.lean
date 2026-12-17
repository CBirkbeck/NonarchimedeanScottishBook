module

public import LocalPerfectoid.Questions.Q20.ScalePoint

/-! # Algebraic divisibility from power estimates on normalized points

On every annulus where d is invertible, the normalized point estimate
bounds the quotient y^(C+1)/d by a constant times the norm of y. Those
norms tend to zero towards the closed fibre. Extending by zero gives
an actual multiple of d in the original ring.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Regions
open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology
open scoped TauCeti.TopCommRingCat

variable {c : ℝ}

section Transfer

variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
    {π : Aˣ} {d y : A} {C : ℕ} {K : ℝ}
    (h : ∀ v : MulRingSeminorm A, IsNonarchimedean v → Continuous v →
      (∀ b : powerBoundedSubring A, v (b : A) ≤ 1) → v (π : A) = c → v y ^ C ≤ K * v d)
    {B : Type} [NormedCommRing B] [IsUltrametricDist B]
    (f : A →+* B) (hf : Continuous f) (s : Scale B c) (hs : f (π : A) = (s.u : B))

include h hf hs in
private lemma pull_estimate (v : MulRingSeminorm B) (hv : IsNonarchimedean v)
    (ht : Continuous v) (hb : ∀ b : powerBoundedSubring B, v (b : B) ≤ 1)
    (he : v (s.u : B) = c) : v (f y) ^ C ≤ K * v (f d) := by
  have h' := h (v.comp f)
  have e : ⇑(v.comp f) = v ∘ f := funext (MulRingSeminorm.comp_apply v f)
  rw [e] at h'
  refine h' (fun a b ↦ ?_) (ht.comp hf) (fun b ↦ ?_) ?_
  · change v (f (a + b)) ≤ max (v (f a)) (v (f b))
    rw [map_add]
    exact hv _ _
  · exact hb ⟨_, mem_powerBoundedSubring.mpr
      ((mem_powerBoundedSubring.mp b.property).map_of_isTateRing hf.continuousAt)⟩
  change v (f (π : A)) = c
  rw [hs, he]

variable (hc : 0 < c) (hc' : c < 1) (hB : IsPowMul (‖·‖ : B → ℝ))
    (hK : 0 ≤ K)

include h hf hs hc hc' hB hK in
/-- Transfer the power inequality to any normalized target, including
the zero ring. -/
theorem norm_power_mul (hC : 0 < C) : ‖f y‖ ^ C ≤ K * ‖f d‖ := by
  rw [← hB (f y) hC]
  apply s.norm_le hc hc' hB (mul_nonneg hK (norm_nonneg _))
  intro v hv ht hb he hle
  rw [map_pow]
  exact (pull_estimate h f hf s hs v hv ht hb he).trans
    (mul_le_mul_of_nonneg_left (hle _) hK)

include h hf hs hc hc' hB hK in
private lemma zero_of_zero (hC : 0 < C) (he : f d = 0) : f y = 0 := by
  have h₀ := norm_power_mul h f hf s hs hc hc' hB hK hC
  rw [he, norm_zero, mul_zero] at h₀
  exact norm_eq_zero.mp ((pow_eq_zero_iff hC.ne').mp
    (le_antisymm h₀ (pow_nonneg (norm_nonneg _) _)))

include h hf hs hc hc' hB hK in
/-- A bound for the quotient on every piece where d is invertible. -/
theorem norm_div_mul (hu : IsUnit (f d)) (b : B) (he : f d * b = f y ^ (C + 1)) :
    ‖b‖ ≤ K * ‖f y‖ := by
  apply s.norm_le hc hc' hB (mul_nonneg hK (norm_nonneg _))
  intro v hv ht hb he' hle
  have hpos : 0 < v (f d) := lt_of_le_of_ne (apply_nonneg _ _) (hu.map v).ne_zero.symm
  apply le_of_mul_le_mul_left _ hpos
  rw [← map_mul, he, map_pow, pow_succ, ← mul_assoc]
  exact mul_le_mul (by rw [mul_comm]; exact pull_estimate h f hf s hs v hv ht hb he')
    (hle _) (apply_nonneg _ _) (mul_nonneg (apply_nonneg _ _) hK)

end Transfer

section Glue

variable {A Z : Type} [NormedCommRing A] [NormedCommRing Z]
    {E F : ℕ → Type} [∀ i, NormedCommRing (E i)] [∀ i, NormedCommRing (F i)]
    {U V : ℕ → Type} [∀ i, NormedCommRing (U i)] [∀ i, NormedCommRing (V i)]
    {a : ∀ i, A →+* E i} {z : A →+* Z}
    [CompleteSpace A] [IsUltrametricDist Z] [∀ i, IsUltrametricDist (E i)]
    {L : ∀ i, E i →+* F i} {R : ∀ i, E (i + 1) →+* F i} {M : ℝ}

/-- A quotient defined on all annuli and vanishing in norm at the
closed fibre gives algebraic divisibility. -/
theorem glue_division (D : BaseCuts U V a z L R M) (hm : 0 ≤ M) (h : DetectsNorm a z)
    (hf : ∀ i x, L i (a i x) = R i (a (i + 1) x)) (d t : A) (hz : z t = 0)
    (hu : ∀ i, IsUnit (a i d)) (b : ∀ i, E i) (he : ∀ i, a i d * b i = a i t)
    (ht : Tendsto (fun i ↦ ‖b i‖) atTop (𝓝 0)) :
    t ∈ Ideal.span {d} := by
  have hh (i : ℕ) : L i (b i) = R i (b (i + 1)) := by
    apply ((hu i).map (L i)).mul_left_cancel
    rw [← map_mul, he, hf, hf, ← map_mul, he]
  obtain ⟨w, ⟨hw, hw'⟩, _⟩ := D.glue_zero hm h b hh ht
  refine Ideal.mem_span_singleton.mpr ⟨w, h.ext ?_ (fun i ↦ ?_)⟩
  · rw [hz, map_mul, hw, mul_zero]
  rw [map_mul, hw', he]

private lemma tends_of_power {f g : ℕ → ℝ} {C : ℕ} (hC : 0 < C) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ^ C ≤ g i) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hg.eventually (gt_mem_nhds (pow_pos hε C))] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf i)]
  exact (pow_lt_pow_iff_left₀ (hf i) hε.le hC.ne').mp ((h i).trans_lt hi)

end Glue

section Laurent

variable (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [CompleteSpace A] [T2Space A]
    [IsTateRing A] [IsPerfectoidTateRing p A]
    (hc : 0 < c) (hc' : c < 1) (π : Aˣ) (hπ : IsTopologicallyNilpotent (π : A))
    (d y : A) {C : ℕ} (hC : 0 < C)

include p hc hc' hπ hC

set_option maxRecDepth 7500 in
/-- A uniform pointwise power bound gives an exact divisibility
statement, with no hypotheses on d and no lower bound on p. -/
theorem extend_zero_power_mul {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ v : MulRingSeminorm A, IsNonarchimedean v → Continuous v →
      (∀ b : powerBoundedSubring A, v (b : A) ≤ 1) → v (π : A) = c → v y ^ C ≤ K * v d) :
    y ^ (C + 1) ∈ Ideal.span {d} := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  let n (i : ℕ) := C * (i + 1)
  have hns : StrictMono n := fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left (Nat.succ_lt_succ h) hC
  have hn := hns.monotone
  let := normA p π hπ hc hc'
  let := normZ p π hπ hc hc' d
  have := z_ultra p π hπ hc hc' d
  let := normU p hc hc' P π d n hπ
  let := normV p hc hc' P π d n hπ
  let := normE p hc hc' P π d n hπ
  let := normF p hc hc' P π d n hπ
  have : ∀ i, IsUltrametricDist (E P π d n i) :=
    fun i ↦ gauge_ultra p π hπ hc hc' _ (annulus_open P π d n i)
  let s := fun i ↦ gaugeScale p π hπ hc hc' _ (annulus_open P π d n i)
  have hp := fun i ↦ gauge_pow p π hπ hc hc' _ (annulus_open P π d n i)
  have hz : z d y = 0 := zero_of_zero h (z d) continuous_quot_mk (zScale p π hπ hc hc' d)
    rfl hc hc' (z_pow p π hπ hc hc' d) hK hC (z_zero d)
  let f := a P π d n
  have hf (i : ℕ) : Continuous (f i) := sectionMap_continuous _
  have hu := annulus_unit P π d n
  let b (i : ℕ) := ↑(hu i).unit⁻¹ * f i y ^ (C + 1)
  have he (i : ℕ) : f i d * b i = f i y ^ (C + 1) := by
    unfold b f
    rw [← mul_assoc, (hu i).mul_val_inv, one_mul]
  have hy : Tendsto (fun i ↦ ‖f i y‖) atTop (𝓝 0) := by
    refine tends_of_power hC (fun _ ↦ norm_nonneg _) (fun i ↦
      norm_power_mul h (f i) (hf i) (s i) rfl hc hc' (hp i) hK hC) ?_
    simpa only [mul_zero] using
      (annulus_tendsto p hc hc' P π d n hπ hns.tendsto_atTop).const_mul K
  have ht : Tendsto (fun i ↦ ‖b i‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦
      norm_div_mul h (f i) (hf i) (s i) rfl hc hc' (hp i) hK (hu i) (b i) (he i)) ?_
    simpa only [mul_zero] using hy.const_mul K
  refine glue_division (cuts p hc hc' P π d n hπ hn) (sq_nonneg _)
    (detect_norm p hc hc' P π d n hπ hns.tendsto_atTop)
    (fun i x ↦ (res_apply (left P π d n hπ hn i) x).trans
      (res_apply (right P π d n hπ hn i) x).symm)
    d _ (by rw [map_pow, hz, zero_pow (Nat.succ_ne_zero _)]) hu b (fun i ↦ ?_) ht
  rw [map_pow]
  exact he i

/-- In particular, the normalized power inequality with constant one
implies membership in the algebraic radical, with explicit exponent. -/
theorem extend_zero_power
    (h : ∀ v : MulRingSeminorm A, IsNonarchimedean v → Continuous v →
      (∀ b : powerBoundedSubring A, v (b : A) ≤ 1) → v (π : A) = c → v y ^ C ≤ v d) :
    y ^ (C + 1) ∈ Ideal.span {d} :=
  extend_zero_power_mul p hc hc' π hπ d y hC zero_le_one
    (fun v hv ht hb he ↦ by rw [one_mul]; exact h v hv ht hb he)

end Laurent

end ScottishTwenty.Shell.Regions
end
