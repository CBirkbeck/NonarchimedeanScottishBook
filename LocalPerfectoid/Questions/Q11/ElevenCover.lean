module

public import LocalPerfectoid.Questions.Q11.ElevenReduction

@[expose] public section

/-!
# Problem 11. A family passing the classical affinoid test

Fix a radius r outside the divisible closure of the value group and nested intervals
[aₙ,bₙ] shrinking to r, with endpoints in the divisible closure. For functions Y, Fₙ
on a strict affinoid with |Y| ≥ |F₀| ≥ |F₁| ≥ … we prove that the domains

  aₙ ≤ |Y| ≤ bₙ,  |Fₙ| ≤ aₙ

have the finite-subcover property after any affinoid pullback landing in their union.
-/

open TauCeti Filter Topology

namespace ScottishEleven

/-- A strictly positive radius which becomes a norm after taking a positive power. -/
def StrictRadius (K : Type*) [Norm K] (r : ℝ) : Prop :=
  0 < r ∧ ∃ m : ℕ, m ≠ 0 ∧ ∃ c : K, r ^ m = ‖c‖

/-- Nested intervals in the positive half-line. -/
structure Intervals (r : ℝ) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  mono : Monotone a
  anti : Antitone b
  lower : ∀ n, a n < r
  upper : ∀ n, r < b n
  left : Tendsto a atTop (𝓝 r)
  right : Tendsto b atTop (𝓝 r)

variable {r : ℝ}

def Intervals.Strict (I : Intervals r) (K : Type*) [Norm K] : Prop :=
  ∀ n, StrictRadius K (I.a n) ∧ StrictRadius K (I.b n)

variable {K : Type*} [NontriviallyNormedField K]

private theorem radius_between (K : Type*) [NontriviallyNormedField K]
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ c, StrictRadius K c ∧ a < c ∧ c < b := by
  obtain ⟨x,hx⟩ := NormedField.exists_one_lt_norm K
  have hx0 := zero_lt_one.trans hx
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖x‖ ((one_lt_div ha).mpr hab)
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    exact hx.not_ge hn.le
  rw [div_pow, lt_div_iff₀ (pow_pos ha n)] at hn
  obtain ⟨m,hm,hm'⟩ := exists_mem_Ico_zpow (pow_pos ha n) hx
  let c := ‖x ^ (m+1)‖ ^ ((n : ℝ)⁻¹)
  have hxp : 0 < ‖x ^ (m+1)‖ := by rw [norm_zpow]; exact zpow_pos hx0 _
  have hc : 0 < c := Real.rpow_pos_of_pos hxp _
  have he : c ^ n = ‖x ^ (m+1)‖ := Real.rpow_inv_natCast_pow hxp.le hn0
  refine ⟨c, ⟨hc, n, hn0, _, he⟩, ?_, ?_⟩
  · rw [← pow_lt_pow_iff_left₀ ha.le hc.le hn0, he, norm_zpow]
    exact hm'
  · rw [← pow_lt_pow_iff_left₀ hc.le (ha.trans hab).le hn0, he, norm_zpow,
      zpow_add₀ hx0.ne', zpow_one, mul_comm]
    exact (mul_le_mul_of_nonneg_left hm hx0.le).trans_lt hn

theorem exists_intervals (K : Type*) [NontriviallyNormedField K] (hr : 0 < r) :
    ∃ I : Intervals r, I.Strict K := by
  let U := {x | StrictRadius K x ∧ x < r}
  let V := {x | StrictRadius K x ∧ r < x}
  have hu (x : ℝ) (hx : x < r) : ∃ c ∈ U, x < c := by
    obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hx hr)
    obtain ⟨c,hc,hc',hc''⟩ := radius_between K ((le_max_right x 0).trans_lt ht) ht'
    exact ⟨c, ⟨hc,hc''⟩, ((le_max_left _ _).trans_lt ht).trans hc'⟩
  have hv (x : ℝ) (hx : r < x) : ∃ c ∈ V, c < x := by
    obtain ⟨c,hc,hc',hc''⟩ := radius_between K hr hx
    exact ⟨c, ⟨hc,hc'⟩, hc''⟩
  have hu' : IsLUB U r := by
    refine ⟨fun _ h ↦ h.2.le, fun x hx ↦ le_of_not_gt fun h ↦ ?_⟩
    obtain ⟨c,hc,hc'⟩ := hu _ h
    exact hc'.not_ge (hx hc)
  have hv' : IsGLB V r := by
    refine ⟨fun _ h ↦ h.2.le, fun x hx ↦ le_of_not_gt fun h ↦ ?_⟩
    obtain ⟨c,hc,hc'⟩ := hv _ h
    exact hc'.not_ge (hx hc)
  obtain ⟨c,hc,-⟩ := hu _ hr
  obtain ⟨d,hd,-⟩ := hv _ (lt_add_one r)
  obtain ⟨a,ha,ha',ha'',haU⟩ := hu'.exists_seq_strictMono_tendsto_of_notMem
    (fun h ↦ lt_irrefl _ h.2) ⟨c,hc⟩
  obtain ⟨b,hb,hb',hb'',hbV⟩ := hv'.exists_seq_strictAnti_tendsto_of_notMem
    (fun h ↦ lt_irrefl _ h.2) ⟨d,hd⟩
  exact ⟨⟨a,b,ha.monotone,hb.antitone,ha',hb',ha'',hb''⟩, fun n ↦ ⟨(haU n).1,(hbV n).1⟩⟩

variable [IsUltrametricDist K] [CompleteSpace K]
    {A : Type*} [CommRing A] [Algebra K A]

/-- A chart given by three inequalities. -/
def region (K : Type*) [NontriviallyNormedField K] {A : Type*} [CommRing A] [Algebra K A]
    (I : Intervals r) (Y : A) (F : ℕ → A) (n : ℕ) : Set (MaximalSpectrum A) :=
  {x | I.a n ≤ pointNorm K x Y ∧ pointNorm K x Y ≤ I.b n ∧ pointNorm K x (F n) ≤ I.a n}

/-- The numerical heart of the admissibility test. -/
theorem finite_cover (hA : IsAffinoidAlgebra K A) (I : Intervals r) (hr : 0 < r)
    (hirr : ¬ StrictRadius K r) (Y : A) (F : ℕ → A)
    (hle : ∀ n x, pointNorm K x (F n) ≤ pointNorm K x Y)
    (hanti : ∀ x, Antitone fun n ↦ pointNorm K x (F n))
    (hcover : ∀ x, ∃ n, x ∈ region K I Y F n) :
    ∃ N, ∀ x, ∃ n ≤ N, x ∈ region K I Y F n := by
  let W (N : ℕ) : Set (MaximalSpectrum A) := {x | ∃ n ≤ N, x ∈ region K I Y F n}
  have hw : Monotone W := by
    rintro n m hnm x ⟨j,hj,hx⟩
    exact ⟨j,hj.trans hnm,hx⟩
  obtain ⟨N,hN⟩ := stabilise_maxima hA W hw
  have hs : supSeminorm K (F N) ≠ r := by
    intro he
    obtain ⟨m, hm, hm'⟩ := hA.exists_supSeminorm_pow_eq_norm
    apply hirr
    exact ⟨hr,m,by omega,he ▸ hm' (F N)⟩
  rcases hs.lt_or_gt with hs | hs
  · obtain ⟨M,hM,hM'⟩ := ((eventually_ge_atTop N).and (I.left.eventually
      (lt_mem_nhds hs))).exists
    refine ⟨M, fun x ↦ ?_⟩
    obtain ⟨j,hx⟩ := hcover x
    rcases le_total j M with hj|hj
    · exact ⟨j,hj,hx⟩
    exact ⟨M,le_rfl,(I.mono hj).trans hx.1,hx.2.1.trans (I.anti hj),
      (hanti x hM).trans ((hA.pointNorm_le_supSeminorm x (F N)).trans (le_of_lt hM'))⟩
  · obtain ⟨M,hM⟩ := (I.right.eventually (gt_mem_nhds hs)).exists
    have hsmall : ∀ x, x ∉ W M → pointNorm K x (F N) < supSeminorm K (F N) := by
      intro x hx
      obtain ⟨j,hj⟩ := hcover x
      have hMj := lt_of_not_ge (fun hjM ↦ hx ⟨j,hjM,hj⟩)
      exact ((hle N x).trans (hj.2.1.trans (I.anti hMj.le))).trans_lt hM
    exfalso
    refine (lt_irrefl (supSeminorm K (F N))) ((hA.supSeminorm_lt_iff (hr.trans hs)).mpr ?_)
    intro x
    by_cases hx : x ∈ W N
    · obtain ⟨j,hj,hx⟩ := hx
      exact ((hanti x hj).trans hx.2.2).trans_lt ((I.lower j).trans hs)
    exact hN _ (hr.trans hs) ⟨M,hsmall⟩ x hx

end ScottishEleven
