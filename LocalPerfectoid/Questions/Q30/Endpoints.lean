module

public import LocalPerfectoid.Questions.Q30.Restricted
public import LocalPerfectoid.Questions.Q30.ScalarField
public import LocalPerfectoid.Questions.Q30.Noetherian

/-!
# Rational endpoint estimates with Tate variables

The same horizontal monomial works for every coefficient of a restricted series.
Density only requires approximating finitely many coefficients at a time. Together with
the open mapping theorem on the scalar cut this gives patching of principal quotients
in arbitrary finite numbers of variables.
-/

@[expose] public section
noncomputable section

namespace ScottishThirty.Patching.Restricted

open TauCeti.Huber Filter Topology

variable {A B C D : Type} [NormedCommRing A] [NormedCommRing B] [NormedCommRing C]
    [NormedCommRing D] [IsUltrametricDist A] [IsUltrametricDist B] [IsUltrametricDist C]
    [IsUltrametricDist D] {n : ℕ}

theorem gaussNorm_le {x : Gauss n A} {s : ℝ} (h : ∀ i, ‖MvPowerSeries.coeff i x.val‖ ≤ s) :
    ‖x‖ ≤ s := by
  obtain ⟨i, hi⟩ := MvPowerSeries.exists_norm_coeff_eq_norm x
  exact hi.ge.trans (h i)

/-- Approximate the large coefficients, leaving the others zero. -/
theorem gaussMap_dense (n : ℕ) {p : B →+* D} (hp : Continuous p) (hd : DenseRange p) :
    DenseRange (gaussMap n p hp) := by
  intro y
  obtain ⟨y, rfl⟩ := gaussEquiv.surjective y
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h (i : Fin n →₀ ℕ) : ∃ x, ‖entry y i - p x‖ < ε ∧ (‖entry y i‖ < ε → x = 0) := by
    by_cases hi : ‖entry y i‖ < ε
    · exact ⟨0, by simpa using hi, fun _ => rfl⟩
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp (hd (entry y i)) ε hε
    exact ⟨x, by rwa [dist_eq_norm] at hx, fun h => (hi h).elim⟩
  choose v hv hv' using h
  have ht : Tendsto v cofinite (𝓝 0) := by
    apply (tendsto_const_nhds (x := (0 : B))).congr'
    filter_upwards [Metric.tendsto_nhds.mp (null y) ε hε] with i hi
    rw [dist_zero_right] at hi
    exact (hv' i hi).symm
  refine ⟨_, Set.mem_range_self (gaussEquiv (ofCoeff v ht)), ?_⟩
  rw [dist_eq_norm, gaussMap_apply, ← map_sub]
  obtain ⟨i, hi⟩ := MvPowerSeries.exists_norm_coeff_eq_norm
    (gaussEquiv (y - map n p hp (ofCoeff v ht)))
  rw [← hi, coe_gaussEquiv]
  change ‖entry (y - map n p hp (ofCoeff v ht)) i‖ < ε
  simpa using hv i

theorem gaussMap_norm_le (n : ℕ) {p : B →+* D} (hp : Continuous p)
    (hn : ∀ x, ‖p x‖ ≤ ‖x‖) (x : Gauss n B) : ‖gaussMap n p hp x‖ ≤ ‖x‖ := by
  apply gaussNorm_le
  intro i
  rw [gaussMap_coe, MvPowerSeries.coeff_map]
  exact (hn _).trans (MvPowerSeries.norm_coeff_le_norm x i)

@[simp] theorem gaussMap_algebraMap {p : B →+* D} (hp : Continuous p) (v : B) :
    gaussMap n p hp (algebraMap B (Gauss n B) v) = algebraMap D (Gauss n D) (p v) := by
  apply Subtype.ext
  rw [gaussMap_coe, MvPowerSeries.coe_algebraMap_isRestrictedSubring,
    MvPowerSeries.map_C, MvPowerSeries.coe_algebraMap_isRestrictedSubring]

/-- A fixed geometrically decaying shift controls every Tate coefficient simultaneously. -/
theorem gauss_endpoint (n : ℕ) {p : B →+* D} (hp : Continuous p) (hd : DenseRange p)
    (hn : ∀ x, ‖p x‖ ≤ ‖x‖) (u v : B) (hu : v * u = 1) (hv : ‖p v‖ ≤ 1)
    (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (decay : ∀ (x : B) (j : ℕ), ‖u ^ j * x‖ ≤ max ‖p x‖ (c ^ j * ‖x‖)) :
    Endpoint (gaussMap n p hp) := by
  apply endpoint_of_decay _ (gaussMap_dense n hp hd) (gaussMap_norm_le n hp hn)
    (algebraMap B (Gauss n B) u) (algebraMap B (Gauss n B) v) _ _ c hc hc'
  · intro x j
    apply gaussNorm_le
    intro i
    rw [← map_pow, Subring.coe_mul, MvPowerSeries.coe_algebraMap_isRestrictedSubring,
      MvPowerSeries.coeff_C_mul]
    refine (decay _ _).trans (max_le_max ?_ (mul_le_mul_of_nonneg_left
      (MvPowerSeries.norm_coeff_le_norm x i) (pow_nonneg hc j)))
    simpa only [gaussMap_coe, MvPowerSeries.coeff_map] using
      MvPowerSeries.norm_coeff_le_norm (gaussMap n p hp x) i
  · rw [← map_mul, hu, map_one]
  · rwa [gaussMap_algebraMap, MvPowerSeries.norm_algebraMap_isRestrictedSubring]

section Algebra

variable {K : Type} [NontriviallyNormedField K]
    [NormedAlgebra K B] [NormedAlgebra K C] [NormedAlgebra K D]

/-- The Gauss map as an algebra map over the common scalar field. -/
def gaussAlgMap (n : ℕ) (p : B →ₐ[K] D) (hp : Continuous p) :
    Gauss n B →ₐ[K] Gauss n D where
  __ := gaussMap n p.toRingHom hp
  commutes' k := by
    rw [IsScalarTower.algebraMap_apply K B (Gauss n B),
      IsScalarTower.algebraMap_apply K D (Gauss n D)]
    exact (gaussMap_algebraMap (p := p.toRingHom) hp _).trans
      (congrArg (algebraMap D (Gauss n D)) (p.commutes k))

variable [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]

/-- The algebra-map version uses the open mapping theorem only on scalar coefficients. -/
theorem gauss_cut (n : ℕ) {l : A →+* B} {r : A →+* C}
    (p : B →ₐ[K] D) (q : C →ₐ[K] D) (H : Cut l r p.toRingHom q.toRingHom)
    (hl : Continuous l) (hr : Continuous r) (hi : Isometry (fun x => (l x, r x)))
    (hp : Endpoint p.toRingHom) (hq : Endpoint q.toRingHom) :
    Cut (gaussMap n l hl) (gaussMap n r hr) (gaussMap n p.toRingHom hp.continuous)
      (gaussMap n q.toRingHom hq.continuous) := by
  obtain ⟨M, _, hM⟩ := bounded_difference p q H hp hq
  exact H.gauss n hl hr hp.continuous hq.continuous hi (M := M) hM

/-- Principal quotients patch in every number of variables. The noetherian hypothesis
on the overlap concerns the whole overlap algebra, with its additional variables. -/
theorem noetherian_modulo_gauss_cut (n : ℕ) [IsNoetherianRing (Gauss n D)]
    {l : A →+* B} {r : A →+* C}
    (p : B →ₐ[K] D) (q : C →ₐ[K] D) (H : Cut l r p.toRingHom q.toRingHom)
    (hl : Continuous l) (hr : Continuous r) (hi : Isometry (fun x => (l x, r x)))
    (hp : Endpoint p.toRingHom) (hq : Endpoint q.toRingHom)
    (hpn : Endpoint (gaussMap n p.toRingHom hp.continuous))
    (hqn : Endpoint (gaussMap n q.toRingHom hq.continuous))
    (e : Gauss n A)
    (hB : IsNoetherianRing (Gauss n B ⧸ Ideal.span {gaussMap n l hl e}))
    (hC : IsNoetherianRing (Gauss n C ⧸ Ideal.span {gaussMap n r hr e})) :
    IsNoetherianRing (Gauss n A ⧸ Ideal.span {e}) := by
  let := IsTateRing.of_normedAlgebra K (Gauss n B)
  let := IsTateRing.of_normedAlgebra K (Gauss n C)
  exact noetherian_modulo_cut (gaussAlgMap n p hp.continuous) (gaussAlgMap n q hq.continuous)
    (gauss_cut n p q H hl hr hi hp hq) hpn hqn e hB hC

end Algebra

end ScottishThirty.Patching.Restricted

namespace ScottishThirty.Graph.Interval

variable {A B : Type} [NormedCommRing A] [NormedCommRing B]
    [IsUltrametricDist A] [IsUltrametricDist B] {G : Tests A} {H : Tests B}
    {F E : Finset ℕ}

open Patching.Restricted

/-- The horizontal lift of a monomial acts diagonally on the graph coefficients and
the same estimate then propagates to the additional power series variables. -/
theorem Respects.gauss_endpoint (m : ℕ) {f : A →+* B} (hf : Respects G F H E f)
    (hd : DenseRange hf.restrict) (hn : ∀ x, ‖f x‖ ≤ ‖x‖)
    (u v : A) (hu : ∀ i ∉ F, G.d i u = 0) (hv : ∀ i ∉ F, G.d i v = 0)
    (he : v * u = 1) (hb : ‖f v‖ ≤ 1) (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (decay : ∀ x : A, ∀ n : ℕ, ‖u ^ n * x‖ ≤ max ‖f x‖ (c ^ n * ‖x‖)) :
    Patching.Endpoint (gaussMap m hf.restrict hf.continuous) := by
  apply Patching.Restricted.gauss_endpoint m hf.continuous hd (hf.norm_le hn) (horizontal G F u hu)
    (horizontal G F v hv) _ _ c hc hc'
  · intro x n
    apply Ambient.norm_le (horizontal G F u hu ^ n * x).val
    intro s
    rw [coeff_horizontal_pow_mul]
    exact (decay _ _).trans (max_le_max (Ambient.coeff_le (hf.restrict x).val s)
      (mul_le_mul_of_nonneg_left (Ambient.coeff_le x.val s) (pow_nonneg hc n)))
  · apply Subtype.ext
    apply Ambient.ext
    intro s
    rw [coeff_horizontal_mul, coeff_horizontal]
    change _ = Ambient.coeff (1 : Ambient A) s
    by_cases h : s = ∅ <;> simp [h,he]
  · apply Ambient.norm_le (hf.restrict (horizontal G F v hv)).val
    intro s
    by_cases h : s = ∅
    · simpa only [coeff_restrict, coeff_horizontal, ite_eq_left h] using hb
    rw [coeff_restrict, coeff_horizontal, ite_eq_right h, map_zero, norm_zero]
    exact zero_le_one

end ScottishThirty.Graph.Interval

namespace ScottishThirty.Annulus

open Graph Radii Scalars Patching.Restricted

variable {F : Type} [Field F] {l r t u v : ℝ}

/-- The restricted power series ring on a constrained interval, in its Gauss norm. -/
abbrev gaussPiece (n : ℕ) (F : Type) [Field F] (h : l ≤ r) (hl : l < b) :=
  Gauss n ↥(piece F h hl)

/-- Restriction on the coefficient interval, fixing every Tate variable. -/
abbrev gaussRestrict (n : ℕ) (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r) (hb : u < b) :=
  gaussMap n (restrict (F := F) hu huv hv hb) (compatible hu huv hv hb).continuous

variable (p : ℕ) [CharP F p] [NeZero p] [PerfectRing F p]

include p in
/-- Both endpoint estimates in the presence of arbitrarily many Tate variables. -/
theorem gauss_endpoints (n : ℕ) (ha : a ≤ l) (hb : r ≤ b) (q : ℚ)
    (hl : l < q) (hr : (q : ℝ) < r) :
    Patching.Endpoint (gaussRestrict (F := F) n hl.le le_rfl le_rfl (hr.trans_le hb)) ∧
    Patching.Endpoint (gaussRestrict (F := F) n le_rfl le_rfl hr.le (hr.trans_le hb)) := by
  have he : (q : ℝ) * q.den = (q.num : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_pos.ne')]
  have ht := hr.trans_le hb
  have hd := scalar_dense (F := F) p
  constructor
  · obtain ⟨hpos, hlt, hone, hdecay⟩ := left_decay (k := Residue F) hl _ _ q.den_pos he
    let i : Exp := (q.num, q.den)
    exact (compatible hl.le le_rfl le_rfl ht).gauss_endpoint n
      (dense_at hd ha hl.le le_rfl ht.le ht) (res_le _ _ _)
      (term i 1) (term (-i) 1) (fun j _ ↦ inner_term _ _ j) (fun j _ ↦ inner_term _ _ j)
      (by rw [term_mul, neg_add_cancel, one_mul, term_one]) hone.le _ hpos.le hlt hdecay
  · obtain ⟨hpos, hlt, hone, hdecay⟩ := right_decay (k := Residue F) hr _ _ q.den_pos he
    let i : Exp := -(q.num, (q.den : ℤ))
    exact (compatible le_rfl le_rfl hr.le ht).gauss_endpoint n
      (dense_at hd (ha.trans hl.le) le_rfl hr.le hb ht) (res_le _ _ _)
      (term i 1) (term (-i) 1) (fun j _ ↦ inner_term _ _ j) (fun j _ ↦ inner_term _ _ j)
      (by rw [term_mul, neg_add_cancel, one_mul, term_one]) hone.le _ hpos.le hlt hdecay

include p in
/-- Strict exactness in the Gauss model. -/
theorem gauss_cut (n : ℕ) (ha : a ≤ l) (hb : r ≤ b) (q : ℚ)
    (hl : l < q) (hr : (q : ℝ) < r) :
    Patching.Cut (gaussRestrict (F := F) n le_rfl hl.le hr.le ((hl.trans hr).trans_le hb))
      (gaussRestrict n hl.le hr.le le_rfl (hr.trans_le hb))
      (gaussRestrict n hl.le le_rfl le_rfl (hr.trans_le hb))
      (gaussRestrict n le_rfl le_rfl hr.le (hr.trans_le hb)) := by
  obtain ⟨M, _, hM⟩ := rational_bound (F := F) p ha hb q hl hr
  exact (rational_cut p ha hb q hl hr).gauss n
    (compatible ..).continuous (compatible ..).continuous
    (compatible ..).continuous (compatible ..).continuous
    (pieces_isometry hl.le hr.le (hr.trans_le hb)) (M := M) hM

include p in
/-- Patching modulo any principal ideal on a constrained annulus. -/
theorem noetherian_modulo_gauss (n : ℕ) (ha : a ≤ l) (hb : r ≤ b) (q : ℚ)
    (hl : l < q) (hr : (q : ℝ) < r)
    [IsNoetherianRing (gaussPiece n F (le_refl (q : ℝ)) (hr.trans_le hb))]
    (e : gaussPiece n F (hl.trans hr).le ((hl.trans hr).trans_le hb))
    (hB : IsNoetherianRing (gaussPiece n F hl.le (hl.trans (hr.trans_le hb)) ⧸
      Ideal.span {gaussRestrict n le_rfl hl.le hr.le ((hl.trans hr).trans_le hb) e}))
    (hC : IsNoetherianRing (gaussPiece n F hr.le (hr.trans_le hb) ⧸
      Ideal.span {gaussRestrict n hl.le hr.le le_rfl (hr.trans_le hb) e})) :
    IsNoetherianRing (gaussPiece n F (hl.trans hr).le ((hl.trans hr).trans_le hb) ⧸
      Ideal.span {e}) := by
  have ht := hr.trans_le hb
  let := pieceAlgebra F ha hl.le ht.le (hl.trans ht)
  let := pieceAlgebra F (ha.trans hl.le) hr.le hb ht
  let := pieceAlgebra F (ha.trans hl.le) le_rfl ht.le ht
  obtain ⟨h₁, h₂⟩ := rational_endpoints (scalar_dense (F := F) p) ha hb q hl hr
  obtain ⟨h₃, h₄⟩ := gauss_endpoints (F := F) p n ha hb q hl hr
  exact noetherian_modulo_gauss_cut n
    (pieceMap F ha hl.le le_rfl le_rfl ht.le ht)
    (pieceMap F (ha.trans hl.le) le_rfl le_rfl hr.le hb ht)
    (rational_cut p ha hb q hl hr)
    (compatible ..).continuous (compatible ..).continuous
    (pieces_isometry hl.le hr.le ht) h₁ h₂ h₃ h₄ e hB hC

open TauCeti.Huber

/-- The algebraic series subring and the Gauss model have the same principal quotients. -/
theorem series_quotient_iff {B : Type} [NormedCommRing B] [IsUltrametricDist B] {n : ℕ}
    (e : Series n B) :
    IsNoetherianRing (Series n B ⧸ Ideal.span {e}) ↔
      IsNoetherianRing (Gauss n B ⧸ Ideal.span {gaussEquiv e}) := by
  let f := Ideal.quotientEquiv (Ideal.span {e}) (Ideal.span {gaussEquiv e}) gaussEquiv
    (by rw [Ideal.map_span, Set.image_singleton]; rfl)
  exact ⟨fun _ => isNoetherianRing_of_ringEquiv _ f,
    fun _ => isNoetherianRing_of_ringEquiv _ f.symm⟩

include p in
/-- Noetherianity on rational pieces where there are no interior thresholds. -/
theorem series_noetherian_piece (n : ℕ) (u v : ℚ) (ha : a ≤ (u : ℝ)) (h : (u : ℝ) ≤ v)
    (hb : (v : ℝ) < b) (hs : ∀ i, (u : ℝ) ≤ s i → (v : ℝ) ≤ s i) :
    IsNoetherianRing (Series n ↥(piece F h (h.trans_lt hb))) := by
  have := strongly_noetherian_piece (F := F) p u v ha h hb hs
  exact isNoetherianRing_of_ringEquiv _ (restrictedMvPowerSeriesCompletionGaussEquiv.trans
    gaussEquiv.symm)

include p in
/-- Form of the ordinary case adapted to the subdivision theorem. -/
theorem series_noetherian_ordinary (n : ℕ) (ha : a ≤ l) (h : l ≤ r) (hb : r ≤ b)
    (hlb : l < b) (il : ¬Irrational l) (ir : ¬Irrational r)
    (hs : ∀ i, l ≤ s i → r ≤ s i) :
    IsNoetherianRing (Series n ↥(piece F h hlb)) := by
  have hr : r < b := hb.lt_of_ne (fun he => ir (he.symm ▸ irrational_b))
  obtain ⟨u, rfl⟩ := not_not.mp il
  obtain ⟨v, rfl⟩ := not_not.mp ir
  exact series_noetherian_piece p n u v ha h hr hs

include p in
/-- Noetherianity modulo an arbitrary series patches at any rational cut, including
for a piece with right endpoint equal to the limiting radius. -/
theorem rational_series_noetherian (n : ℕ) (ha : a ≤ l) (hb : r ≤ b) (q : ℚ)
    (hl : l < q) (hr : (q : ℝ) < r)
    (g : Series n ↥(piece F (hl.trans hr).le ((hl.trans hr).trans_le hb)))
    (left : IsNoetherianRing (Series n ↥(piece F hl.le (hl.trans (hr.trans_le hb))) ⧸
      Ideal.span {(Patching.Restricted.map n
        (restrict le_rfl hl.le hr.le ((hl.trans hr).trans_le hb)) (compatible ..).continuous g)}))
    (right : IsNoetherianRing (Series n ↥(piece F hr.le (hr.trans_le hb)) ⧸
      Ideal.span {(Patching.Restricted.map n
        (restrict hl.le hr.le le_rfl (hr.trans_le hb)) (compatible ..).continuous g)})) :
    IsNoetherianRing (Series n ↥(piece F (hl.trans hr).le ((hl.trans hr).trans_le hb)) ⧸
      Ideal.span {g}) := by
  have ht := hr.trans_le hb
  have := strongly_noetherian_overlap (F := F) p q (ha.trans hl.le) ht
  have : IsNoetherianRing (gaussPiece n F (le_refl (q : ℝ)) ht) :=
    isNoetherianRing_of_ringEquiv _ restrictedMvPowerSeriesCompletionGaussEquiv
  apply (series_quotient_iff g).mpr
  apply noetherian_modulo_gauss p n ha hb q hl hr
  · rw [gaussRestrict, gaussMap_apply]
    exact (series_quotient_iff _).mp left
  · rw [gaussRestrict, gaussMap_apply]
    exact (series_quotient_iff _).mp right

end ScottishThirty.Annulus
end
