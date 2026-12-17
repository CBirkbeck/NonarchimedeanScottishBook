module
public import LocalPerfectoid.Questions.Q30.ScalarField
public import LocalPerfectoid.Questions.Q30.Extend

/-!
# The universal property of a rational outer annulus

Bounded solutions of the difference problem make the global restrictions
dense on the right. The telescoping polynomial estimate gives continuous
extension to this piece for every target in which the inverse monomial
of the cut is power bounded.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open Graph Correction Radii Filter Topology TauCeti TauCeti.Huber
open scoped Classical

variable {F : Type} [Field F] {l r t : ℝ}

theorem whole_bijective (F : Type) [Field F] : Function.Bijective (whole F) := by
  constructor
  · intro x y h
    have he := congrArg Subtype.val h
    exact Subtype.ext he
  · intro x
    have hx : x.val ∈ Interval.ring (tests F) ∅ := by
      rw [← global_piece]
      exact x.property
    exact ⟨(Interval.globalEquiv (tests F)).symm ⟨x.val, hx⟩, rfl⟩

def monicTerm (F : Type) [Field F] (h : l ≤ r) (hl : l < b) (z : Exp) : piece F h hl :=
  Interval.horizontal _ _ (term z 1) fun j _ ↦ inner_term h z j

theorem restrict_monicTerm (F : Type) [Field F] {u v : ℝ} (hu : l ≤ u) (h : u ≤ v)
    (hv : v ≤ r) (hb : u < b) (z : Exp) :
    restrict hu h hv hb (monicTerm F (hu.trans (h.trans hv)) (hu.trans_lt hb) z) =
      monicTerm F h hb z := by
  apply Subtype.ext
  apply Ambient.ext
  intro s
  change res hu h hv
    (Ambient.coeff (monicTerm F (hu.trans (h.trans hv)) (hu.trans_lt hb) z).val s) = _
  simp [monicTerm, apply_ite (res hu h hv), res_term]

theorem monicTerm_mul (F : Type) [Field F] (h : l ≤ r) (hl : l < b) (z : Exp) :
    monicTerm F h hl (-z) * monicTerm F h hl z = 1 := by
  apply Subtype.ext
  apply Ambient.ext
  intro s
  rw [monicTerm, monicTerm, Interval.coeff_horizontal_mul, Interval.coeff_horizontal]
  change _ = Ambient.coeff (1 : Ambient (SectionRing F l r)) s
  simp [mul_ite, term_mul, term_one]

theorem monicTerm_le (F : Type) [Field F] (h : l ≤ r) (hl : l < b) (z : Exp) :
    ‖monicTerm F h hl z‖ ≤ ‖(term z 1 : SectionRing F l r)‖ := by
  apply Ambient.norm_le (monicTerm F h hl z).val
  intro s
  rw [monicTerm, Interval.coeff_horizontal]
  split
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

theorem term_decay (F : Type) [Field F] (hl : l < t) (hr : t < r) (hb : r ≤ b)
    (H : ℤ) (D : ℕ) (hD : 0 < D) (he : t * D = (H : ℝ))
    (x : piece F (hl.trans hr).le ((hl.trans hr).trans_le hb))
    (ε : ℝ) (hε : ‖restrict hl.le hr.le le_rfl (hr.trans_le hb) x‖ < ε) :
    ∃ N : ℕ, 0 < N ∧ ‖restrict le_rfl hl.le hr.le ((hl.trans hr).trans_le hb)
      (monicTerm F (hl.trans hr).le ((hl.trans hr).trans_le hb) (H, D) ^ N * x)‖ ≤ ε := by
  let i : Exp := (H, D)
  obtain ⟨hp, ht, _, hd⟩ := left_decay (k := Residue F) hl H D hD he
  let L := restrict (F := F) le_rfl hl.le hr.le ((hl.trans hr).trans_le hb)
  let R' := restrict (F := F) hl.le hr.le le_rfl (hr.trans_le hb)
  have htend : Tendsto (fun n : ℕ ↦ wt l i ^ n * ‖L x‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le ht).mul_const ‖L x‖
  obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (htend.eventually (gt_mem_nhds ((norm_nonneg _).trans_lt hε)))).exists
  refine ⟨n, hn, ?_⟩
  rw [map_mul, map_pow, restrict_monicTerm]
  apply Ambient.norm_le (monicTerm F hl.le (hl.trans (hr.trans_le hb)) i ^ n * L x).val
  intro s
  rw [monicTerm, Interval.coeff_horizontal_pow_mul]
  apply (hd _ n).trans
  apply max_le
  · have eq : ev hl.le le_rfl (Ambient.coeff (L x).val s) =
        ev le_rfl hr.le (Ambient.coeff (R' x).val s) := cut_comm hl.le hr.le (Ambient.coeff x.val s)
    rw [eq]
    exact ((ev_le _ _ _).trans (Ambient.coeff_le (R' x).val s)).trans hε.le
  · exact (mul_le_mul_of_nonneg_left (Ambient.coeff_le (L x).val s)
      (pow_nonneg hp.le _)).trans hn'.le

variable (F : Type) [Field F] (p : ℕ) [CharP F p] [NeZero p] [PerfectRing F p]
variable (q : ℚ) (hl : a < (q : ℝ)) (hr : (q : ℝ) < b)

include p in
theorem outer_dense : DenseRange (fromGlobal (F := F) hl.le hr.le le_rfl hr) := by
  obtain ⟨M, hM, hd⟩ := rational_bound (F := F) p le_rfl le_rfl q hl hr
  have H := rational_cut (F := F) p le_rfl le_rfl q hl hr
  exact (H.dense_right (dense_at (scalar_dense p) le_rfl hl.le le_rfl hr.le hr) M hM hd).comp
    (whole_bijective F).2.denseRange (compatible hl.le hr.le le_rfl hr).continuous

theorem outer_cont : Continuous (fromGlobal (F := F) hl.le hr.le le_rfl hr) := by
  have h : Isometry (whole F) := AddMonoidHomClass.isometry_of_norm _ fun _ ↦ rfl
  exact (compatible hl.le hr.le le_rfl hr).continuous.comp h.continuous

def chartVariable (F : Type) [Field F] (q : ℚ) : A F :=
  Graph.pure (term (-(q.num, (q.den : ℤ))) 1) fun j ↦ test_const j _

local instance fieldOuterChart : NontriviallyNormedField (Fibre F b) := field irrational_b

include hr in
theorem chartVariable_le : ‖(inputs F).coordinates.ρ (chartVariable F q)‖ ≤ 1 := by
  have he : (q : ℝ) * q.den = (q.num : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_pos.ne')]
  change ‖ev a_le_b le_rfl (term (-(q.num, (q.den : ℤ))) 1 : Base F)‖ ≤ 1
  rw [ev_term, norm_term _ one_ne_zero, W, max_self]
  exact (right_decay (k := Residue F) hr _ _ q.den_pos he).2.1.le

theorem whole_variable :
    whole F (chartVariable F q) =
      monicTerm F a_le_b ((a_lt_s 0).trans (s_lt_b 0)) (-(q.num, (q.den : ℤ))) := by
  apply Subtype.ext
  apply Ambient.ext
  intro s
  rw [monicTerm, Interval.coeff_horizontal]
  change (if s = ∅ then term (-(q.num, (q.den : ℤ))) 1 else if s = {0} then 0 else 0) = _
  simp

include p in
theorem right_expansion :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : piece F a_le_b (hl.trans hr)) (ε : ℝ),
      ‖restrict hl.le hr.le le_rfl hr x‖ < ε →
      ∃ (N : ℕ) (c : ℕ → ↥(piece F a_le_b (hl.trans hr))),
        ∑ j ∈ Finset.range N, monicTerm F a_le_b (hl.trans hr)
          (-(q.num, (q.den : ℤ))) ^ j * c j = x ∧ ∀ j, ‖c j‖ ≤ K * ε := by
  have he : (q : ℝ) * q.den = (q.num : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_pos.ne')]
  let i : Exp := (q.num, q.den)
  let m := monicTerm F a_le_b (hl.trans hr)
  have H := rational_cut (F := F) p le_rfl le_rfl q hl hr
  obtain ⟨M, hM, hd⟩ := rational_bound (F := F) p le_rfl le_rfl q hl hr
  have hv : ‖restrict hl.le le_rfl le_rfl hr
      (restrict le_rfl hl.le hr.le (hl.trans hr) (m i))‖ ≤ 1 := by
    unfold m
    rw [restrict_monicTerm, restrict_monicTerm]
    apply (monicTerm_le ..).trans
    rw [norm_term _ one_ne_zero, W, max_self]
    simp [i, wt, he]
  exact H.chart_bound
    (fun x ↦ (Interval.norm_eq_max (compatible le_rfl hl.le hr.le (hl.trans hr))
      (compatible hl.le hr.le le_rfl hr) (norm_cut hl.le hr.le) x).le)
    ((compatible le_rfl le_rfl hr.le hr).norm_le (res_le _ _ _))
    M hM hd (m (-i)) (m i) (monicTerm_mul ..) hv
    (term_decay F hl hr le_rfl _ _ q.den_pos he)

theorem transfer_expansion {S T B : Type} [NormedCommRing S] [NormedCommRing T] [NormedCommRing B]
    (e : S →+* T) (h : Function.Bijective e) (hn : ∀ x, ‖e x‖ = ‖x‖)
    (r : T →+* B) (u : S) (v : T) (he : e u = v) {K : ℝ}
    (H : ∀ (x : T) (ε : ℝ), ‖r x‖ < ε →
      ∃ (N : ℕ) (c : ℕ → T), ∑ i ∈ Finset.range N, v ^ i * c i = x ∧ ∀ i, ‖c i‖ ≤ K * ε) :
    ∀ (x : S) (ε : ℝ), ‖(r.comp e) x‖ < ε →
      ∃ (N : ℕ) (c : ℕ → S), ∑ i ∈ Finset.range N, u ^ i * c i = x ∧ ∀ i, ‖c i‖ ≤ K * ε := by
  intro x ε hx
  obtain ⟨N, c, hc, hc'⟩ := H (e x) ε hx
  choose d hd using fun j ↦ h.2 (c j)
  refine ⟨N, d, h.1 ?_, fun j ↦ ?_⟩
  · rw [map_sum]
    simp only [map_mul, map_pow, hd, he]
    exact hc
  · rw [← hn, hd]
    exact hc' j

include p in
theorem outer_expansion :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : A F) (ε : ℝ), ‖fromGlobal hl.le hr.le le_rfl hr x‖ < ε →
      ∃ (N : ℕ) (c : ℕ → A F), ∑ i ∈ Finset.range N, chartVariable F q ^ i * c i = x ∧
        ∀ i, ‖c i‖ ≤ K * ε := by
  obtain ⟨K, hK, h⟩ := right_expansion F p q hl hr
  exact ⟨K, hK, transfer_expansion (whole F) (whole_bijective F) (fun _ ↦ rfl)
    (restrict hl.le hr.le le_rfl hr) _ _ (whole_variable F q) h⟩

include p in
theorem outer_extension
    (C : Type) [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [NonarchimedeanRing C] [T2Space C] [CompleteSpace C] (f : A F →+* C)
    (hc : Continuous f) (hu : IsPowerBounded (f (chartVariable F q))) :
    ∃ h : piece F hr.le hr →+* C, Continuous h ∧
      h.comp (fromGlobal hl.le hr.le le_rfl hr) = f := by
  obtain ⟨K, hK, h⟩ := outer_expansion F p q hl hr
  have hi : Function.Injective (fromGlobal (F := F) hl.le hr.le le_rfl hr) :=
    fun _ _ he ↦ (whole_bijective F).1 ((compatible hl.le hr.le le_rfl hr).injective
      (res_inj ..) he)
  exact Patching.extend_of_chart_bound _ hi (outer_dense F p q hl hr) _ hK h _ hc hu

end ScottishThirty.Annulus
end
