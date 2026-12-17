module
public import LocalPerfectoid.Questions.Q20.SequenceWeight

/-! # Failure of first countability after passing to the radical double -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary.Double
open Function Topology Filter

variable {A K : Type} [NormedCommRing A] [NormedField K]

variable (ρ : ℕ → A →+* K) (hρ : ∀ i a, ‖ρ i a‖ ≤ ‖a‖)
  (sep : ∀ a b : A, (∀ n, ρ n a = ρ n b) → a = b)
  (full : ∀ (x : ℕ → K) (C : ℝ), (∀ n, ‖x n‖ ≤ C) →
      ∃ a : A, (∀ n, ρ n a = x n) ∧ ‖a‖ ≤ C)

include sep full in
private theorem slow {π : K} (hr : ‖π‖ < 1)
    {d : A} (hd : ∀ i, ρ i d = π ^ i) (n : ℕ) :
    ∃ x : ring A (Ideal.span {d}).radical,
      ∀ k : ℕ, ρ ((n + 1) * k) (x.val.1 - x.val.2) = π ^ k := by
  let e := n + 1
  let f : ℕ → K := fun j ↦ if e ∣ j then π ^ (j / e) else 0
  let g : ℕ → K := fun j ↦ if e ∣ j then 1 else 0
  obtain ⟨a, ha, _⟩ := full f 1 fun j ↦ by
    dsimp [f]
    split
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hr.le
    · simp
  obtain ⟨b, hb, _⟩ := full g 1 fun j ↦ by dsimp [g]; split <;> simp
  have he : 0 < e := Nat.succ_pos _
  have ha' : a ∈ (Ideal.span {d}).radical := by
    refine ⟨e, Ideal.mem_span_singleton.mpr ⟨b, ?_⟩⟩
    apply sep
    intro j
    rw [map_pow, ha, map_mul, hd, hb]
    dsimp only [f, g]
    split
    · rename_i h
      rw [mul_one, ← pow_mul, Nat.div_mul_cancel h]
    · simp [he.ne']
  refine ⟨⟨(a, 0), (mem A _).mpr (by simpa)⟩, fun k ↦ ?_⟩
  change ρ (e * k) (a - 0) = _
  rw [sub_zero, ha]
  simp [f, Nat.mul_div_cancel_left _ he]

private theorem scaling {M : Type} [AddCommGroup M] [Module A M] [TopologicalSpace M]
    [ContinuousSMul A M] [FirstCountableTopology M] (x : ℕ → M)
    (v : A) (hv : ‖v‖ < 1) :
    ∃ c : ℕ → ℕ, Tendsto (fun n ↦ v ^ (c n) • x n) atTop (𝓝 0) := by
  obtain ⟨U, hU⟩ := (𝓝 (0 : M)).exists_antitone_basis
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hv
  have hex (n) : ∃ j : ℕ, v ^ j • x n ∈ U n := by
    have ht' : Tendsto (fun j ↦ v ^ j • x n) atTop (𝓝 0) := by
      simpa using ht.smul_const (x n)
    exact (ht'.eventually (hU.toHasBasis.mem_of_mem (i := n) trivial)).exists
  choose c hc using hex
  exact ⟨c, hU.tendsto hc⟩

include hρ sep full in
/-- The module topology on this Swan algebra cannot be first countable. -/
theorem not_first_countable {π : K} (hπ : π ≠ 0) (hr : ‖π‖ < 1)
    {d : A} (hd : ∀ i, ρ i d = π ^ i)
    {S : Type} [CommRing S] [Algebra A S] [TopologicalSpace S] [IsModuleTopology A S]
    (e : S ≃ₐ[A] ring A (Ideal.span {d}).radical) :
    ¬FirstCountableTopology S := by
  intro h
  choose x hx using slow ρ sep full hr hd
  obtain ⟨v, hv, hv'⟩ := full (fun _ ↦ π) ‖π‖ fun _ ↦ le_rfl
  obtain ⟨c, hc⟩ := scaling (fun n ↦ e.symm (x n)) v (hv'.trans_lt hr)
  obtain ⟨k, f, hf⟩ := multiplier ρ hρ sep full hπ hr hd c
  let F := f.comp e.toLinearMap
  have ht := ((IsModuleTopology.continuous_of_linearMap F).tendsto _).comp hc
  rw [map_zero] at ht
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp ht 1 zero_lt_one).exists
  let i := (n + 1) * k n
  have h₁ : ρ i (F (v ^ (c n) • e.symm (x n))) = 1 := by
    change ρ i (f (e _)) = 1
    rw [map_smul, e.apply_symm_apply, map_smul, smul_eq_mul, map_mul, map_pow, hv]
    dsimp only [i]
    rw [hf, hx, pow_add, mul_left_comm, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ hπ)
      (pow_ne_zero _ hπ))]
  rw [dist_zero_right] at hn
  have h₂ := (hρ i _).trans_lt hn
  change ‖ρ i (F _)‖ < 1 at h₂
  rw [h₁, norm_one] at h₂
  exact lt_irrefl _ h₂

end ScottishTwenty.Ordinary.Double
end
