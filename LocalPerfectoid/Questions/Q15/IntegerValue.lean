module

public import LocalPerfectoid.Questions.Q15.IntegerComplete
public import Mathlib.FieldTheory.Perfect

/-! # Recovering the full real value group from the ideal condition -/

@[expose] public section
noncomputable section
namespace ScottishFifteen
open TauCeti Metric UniformSpace Filter
open scoped NormedField Valued

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- The intersection assertion without the simultaneous coset assertion. -/
def BoundedIntersections (V : Type) [CommRing V] : Prop :=
  ∀ (L : ℕ → Ideal V), Antitone L → (∀ i, (L i).FG) →
    ∀ d : V, d ≠ 0 → (∀ i, ∀ x ∈ L 0, d * x ∈ L i) → (⨅ i, L i).FG

private theorem realize_small (hK : ∀ r s : ℝ, 0 ≤ r → r < s → ∃ x : K, r < ‖x‖ ∧ ‖x‖ < s)
    (h : BoundedIntersections (Valued.integer K)) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ x : K, ‖x‖ = r := by
  let S := (fun x : K ↦ ‖x‖) '' {x | r < ‖x‖ ∧ ‖x‖ ≤ 1}
  have hS : S.Nonempty := ⟨_, 1, by simpa using hr', rfl⟩
  have hle : ∀ a ∈ S, r ≤ a := by rintro _ ⟨x, hx, rfl⟩; exact hx.1.le
  have hinf : sInf S = r := by
    apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt hS hle
    intro w hw
    obtain ⟨x, hx, hx'⟩ := hK _ _ hr.le (lt_min hw hr')
    exact ⟨_, ⟨x, ⟨hx, (hx'.trans_le (min_le_right _ _)).le⟩, rfl⟩, hx'.trans_le (min_le_left _ _)⟩
  obtain ⟨u, hu, hlim, huS⟩ := exists_seq_tendsto_sInf hS ⟨r, hle⟩
  rw [hinf] at hlim
  have hri (i) := hle _ (huS i)
  choose x hx hxu using huS
  let b : ℕ → Valued.integer K := fun i ↦ ⟨x i, Valued.integer.mem_iff_norm_le_one.mpr (hx i).2⟩
  let L := fun i ↦ Ideal.span {b i}
  have hm (i) (z : Valued.integer K) : z ∈ L i ↔ ‖(z : K)‖ ≤ u i := by
    unfold L
    rw [Ideal.mem_span_singleton, Valued.integer.dvd_iff_norm_le, ← hxu i]
  have hl : Antitone L := fun i j hij z hz ↦ (hm i _).mpr (((hm j _).mp hz).trans (hu hij))
  obtain ⟨d, hd, hd'⟩ := NormedField.exists_norm_lt K hr
  let D : Valued.integer K := ⟨d, Valued.integer.mem_iff_norm_le_one.mpr (hd'.trans hr').le⟩
  have hd0 : D ≠ 0 := fun hz ↦ norm_pos_iff.mp hd (congrArg Subtype.val hz)
  have hlow (i) (z : Valued.integer K) (_hz : z ∈ L 0) : D * z ∈ L i := by
    apply (hm i _).mpr
    change ‖d * (z : K)‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_right hd.le (Valued.integer.mem_iff_norm_le_one.mp z.property)).trans
      (hd'.le.trans (hri i))
  have := IsBezout.isPrincipal_of_FG _ (h L hl (fun _ ↦ Submodule.fg_span_singleton _)
    D hd0 hlow)
  let a := Submodule.IsPrincipal.generator (⨅ i, L i)
  have he : Ideal.span {a} = ⨅ i, L i := Submodule.IsPrincipal.span_singleton_generator _
  have ha : a ∈ ⨅ i, L i := he ▸ (Ideal.subset_span (Set.mem_singleton a) : a ∈ Ideal.span {a})
  refine ⟨a, le_antisymm (ge_of_tendsto hlim (Eventually.of_forall fun i ↦
    (hm i _).mp (Ideal.mem_iInf.mp ha i))) ?_⟩
  by_contra! hlt
  obtain ⟨y, hy, hy'⟩ := hK _ _ (norm_nonneg _) hlt
  let z : Valued.integer K := ⟨y, Valued.integer.mem_iff_norm_le_one.mpr (hy'.trans hr').le⟩
  have hz : z ∈ Ideal.span {a} := by
    rw [he]
    exact Ideal.mem_iInf.mpr fun i ↦ (hm i _).mpr (hy'.le.trans (hri i))
  exact hy.not_ge (Valued.integer.dvd_iff_norm_le.mp (Ideal.mem_span_singleton.mp hz))

/-- Over a densely valued field the principal intersection part of the
bounded ideals hypothesis forces all positive real norms to occur. -/
theorem full_of_intersections (hK : ∀ r s : ℝ, 0 ≤ r → r < s → ∃ x : K, r < ‖x‖ ∧ ‖x‖ < s)
    (h : BoundedIntersections (Valued.integer K)) :
    ∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r := by
  intro r hr
  obtain ⟨u, hu, hu'⟩ := NormedField.exists_norm_lt K (inv_pos.mpr hr)
  obtain ⟨x, hx⟩ := realize_small hK h (mul_pos hr hu) (by
    rw [mul_comm]
    exact (lt_div_iff₀ hr).mp (by rwa [one_div]))
  exact ⟨x / u, by rw [norm_div, hx, mul_div_cancel_right₀ _ hu.ne']⟩

theorem full_of_boundedIdeals (hK : ∀ r s : ℝ, 0 ≤ r → r < s → ∃ x : K, r < ‖x‖ ∧ ‖x‖ < s)
    (h : BoundedIdeals (Valued.integer K)) :
    ∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r :=
  full_of_intersections hK fun L hl hg d hd hb ↦ (h L hl hg d hd hb).1

/-- A perfect field with a nontrivial valuation has dense norm group. -/
theorem dense_norm_perfect (K : Type) [NontriviallyNormedField K]
    (p : ℕ) [hp : Fact p.Prime] [PerfectRing K p] :
    ∀ r s : ℝ, 0 ≤ r → r < s → ∃ x : K, r < ‖x‖ ∧ ‖x‖ < s := by
  intro r s hr hs
  rcases hr.eq_or_lt with hzero | hr'
  · rw [← hzero] at hs ⊢
    exact NormedField.exists_norm_lt K hs
  obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm K
  have hs' := (one_lt_div hr').mpr hs
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖x‖ hs'
  obtain ⟨a, ha⟩ := (PerfectRing.bijective_frobenius (R := K) (p := p ^ m)).2 x
  change a ^ p ^ m = x at ha
  rw [← ha, norm_pow] at hx hm
  have ha1 : 1 < ‖a‖ :=
    lt_of_pow_lt_pow_left₀ (p ^ m) (norm_nonneg _) (by rwa [one_pow])
  have hlt : ‖a‖ < s / r := lt_of_pow_lt_pow_left₀ (p ^ m) (zero_le_one.trans hs'.le)
    (hm.trans_le (pow_le_pow_right₀ hs'.le (Nat.lt_pow_self hp.out.one_lt).le))
  obtain ⟨j, hj, hj'⟩ := exists_mem_Ico_zpow hr' ha1
  refine ⟨a ^ (j + 1), ?_⟩
  rw [norm_zpow]
  refine ⟨hj', ?_⟩
  rw [zpow_add_one₀ (zero_lt_one.trans ha1).ne']
  exact (mul_le_mul_of_nonneg_right hj (norm_nonneg _)).trans_lt
    (by rw [mul_comm]; exact (lt_div_iff₀ hr').mp hlt)

/-- In particular the chain hypothesis detects both conditions for perfect
fields in positive characteristic, even without completeness of the field. -/
theorem boundedIdeals_integer_iff_perfect (K : Type) [NontriviallyNormedField K]
    [IsUltrametricDist K] (p : ℕ) [hp : Fact p.Prime] [PerfectRing K p] :
    BoundedIdeals (Valued.integer K) ↔
      (∀ r : ℝ, 0 < r → ∃ x : K, ‖x‖ = r) ∧ SphericallyCompleteSpace (Completion K) := by
  refine ⟨fun h ↦ ?_, fun ⟨hK, _⟩ ↦ boundedIdeals_integer K hK⟩
  have hd := dense_norm_perfect K p
  have hK := full_of_boundedIdeals hd h
  exact ⟨hK, sphericallyComplete_completion_of_boundedIdeals hK h⟩

end ScottishFifteen
end
