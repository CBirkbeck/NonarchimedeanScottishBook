module

public import LocalPerfectoid.Questions.Q30.Local
public import LocalPerfectoid.Questions.Q30.Expansion

/-!
# Density and endpoint shifts on the constrained annulus

A free variable at a cut is a limit of global jets whose ordinary terms
tend to zero there. Together with ordinary density of the empty coefficient,
this gives density of restriction from each side. Rational powers of the
annulus coordinate give the shifts in the noetherian patching argument.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open Graph Correction Radii
open scoped Classical

variable {F : Type} [Field F] {l r t : ℝ}

/-- On a piece crossing no threshold, contractivity at both endpoints
controls every constrained component in the full interval norm. -/
theorem interval_contraction (h : l ≤ r) (hl : l < b) (hs : ∀ i, l ≤ s i → r ≤ s i) :
    ∀ i ∉ free hl, ∀ x y, (inner F h).res i y = (inner F h).d i x → ‖y‖ ≤ ‖x‖ := by
  intro i hi x y he
  have hi' := (active hl).mp hi
  change ev le_rfl h y = (if w : l ≤ s i then probe le_rfl h w else 0) x at he
  rw [dite_eq_left hi'] at he
  have he' := (equation_iff h le_rfl (hs i hi') x y).mp he
  rw [endpoints h y, he, he']
  exact max_le (D_bound _ _ _ _ _) (D_bound _ _ _ _ _)

/-- In particular all active coordinates are contractive on a singleton. -/
theorem singleton_contraction (ht : t < b) :
    ∀ i ∉ free ht, ∀ x y, (inner F (le_refl t)).res i y = (inner F (le_refl t)).d i x →
      ‖y‖ ≤ ‖x‖ :=
  interval_contraction le_rfl ht fun _ hi ↦ hi

/-- Laurent monomials with coefficient one have zero derivative. -/
theorem inner_term (hlr : l ≤ r) (z : Exp) (i : ℕ) :
    (inner F hlr).d i (term z 1) = 0 := by
  change (if h : l ≤ s i then probe le_rfl hlr h else 0) (term z 1 : SectionRing F l r) = 0
  split
  · rw [probe_term]
    have h := Rational.leibniz (c l l : Residue F →+* Fibre F l)
      (extra (unit (1, 0)) (unit (0, 1)) (c l l) i (s i)) 1 1
    change tangent l l i (1 * 1 : Residue F) =
      c l l 1 * tangent l l i (1 : Residue F) + c l l 1 * tangent l l i (1 : Residue F) at h
    simp only [map_one, one_mul] at h
    have he := add_left_cancel (h.symm.trans (add_zero _).symm)
    rw [he, mul_zero]
  rfl

/-- Write the global graph as a piece, preserving the ambient coefficients. -/
def whole (F : Type) [Field F] :
    A F →+* piece F a_le_b ((a_lt_s 0).trans (s_lt_b 0)) :=
  (ambientMap (tests F)).codRestrict _ fun x ↦ by
    rw [global_piece]
    exact (Interval.globalEquiv (tests F) x).property

/-- Restriction of a global graph section to an interval. -/
def fromGlobal (ha : a ≤ l) (hlr : l ≤ r) (hb : r ≤ b) (hl : l < b) :
    A F →+* piece F hlr hl :=
  (restrict ha hlr hb hl).comp (whole F)

theorem coeff_fromGlobal (ha : a ≤ l) (hlr : l ≤ r) (hb : r ≤ b) (hl : l < b)
    (x : A F) (J : Finset ℕ) :
    Ambient.coeff (fromGlobal ha hlr hb hl x).val J = res ha hlr hb (atSet J x) := rfl

theorem restrict_fromGlobal (ha : a ≤ l) (hl : l ≤ t) (hr : t ≤ r) (hb : r ≤ b)
    (ht : t < b) (x : A F) :
    restrict hl le_rfl hr ht (fromGlobal ha (hl.trans hr) hb (hl.trans_lt ht) x) =
      fromGlobal (ha.trans hl) le_rfl ht.le ht x := by
  apply Subtype.ext
  apply Ambient.ext
  intro J
  change res hl le_rfl hr (res ha (hl.trans hr) hb (atSet J x)) = _
  rw [res_res]
  rfl

/-- The scalar whose graph has singleton coefficient exactly one at index i. -/
def jetScalar (i n : ℕ) : Base F :=
  term (-(⌈s i * n⌉, (n : ℤ))) (symbol i (.initial n))

theorem jetScalar_deriv (i n j : ℕ) :
    (tests F).d j (jetScalar i n) = if j = i then (tests F).res j 1 else 0 := by
  rw [jetScalar, test_term]
  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl, initial, term_mul, neg_add_cancel, one_mul, term_one, map_one]
  rw [ite_eq_right h, partial_symbol, weights, extra, ite_eq_right (Ne.symm h), mul_zero]

/-- Global jets approximating the free generator at any larger radius. -/
def freeJet (i n : ℕ) : A F :=
  jet i (jetScalar i n) 1 (jetScalar_deriv i n) (d_one (tests F))

theorem jet_small {i : ℕ} (hi : s i < t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ‖(term (-(⌈s i * n⌉, (n : ℤ))) (symbol i (.initial n)) : Fibre F t)‖ < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 - Real.log δ) / (t - s i))
  have hh := (div_lt_iff₀ (sub_pos.mpr hi)).mp hn
  have hx : (symbol i (.initial n) : Residue F) ≠ 0 := letterVar_ne_zero _ _
  refine ⟨n, ?_⟩
  rw [norm_term _ hx, W, max_self, wt]
  refine lt_of_lt_of_eq (Real.exp_lt_exp.mpr ?_) (Real.exp_log hδ)
  simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, Int.cast_natCast, neg_neg]
  linarith [Int.ceil_lt_add_one (s i * n)]

/-- There is no cost on extending a jet to the right of a radius
at which its scalar is small. Its Laurent degree is nonpositive. -/
theorem freeJet_small (ha : a ≤ t) (hr : t ≤ r) (hb : r ≤ b) (ht : t < b)
    (i : ℕ) (hi : i ∈ free ht) (δ : ℝ) (hδ : 0 < δ) :
    ∃ x : A F, ‖Ambient.coeff (fromGlobal ha hr hb ht x).val ∅‖ < δ ∧
      ∀ J ⊆ free ht, J ≠ ∅ → Ambient.coeff (fromGlobal ha hr hb ht x).val J =
        if J = {i} then 1 else 0 := by
  obtain ⟨n, hn⟩ := jet_small (F := F) (lt_of_not_ge (fun h ↦ (active ht).mpr h hi)) hδ
  refine ⟨freeJet i n, ?_, ?_⟩
  · rw [coeff_fromGlobal]
    change ‖res ha hr hb (jetScalar i n : Base F)‖ < δ
    rw [jetScalar, res_term]
    refine lt_of_le_of_lt ?_ hn
    have hx : (symbol i (.initial n) : Residue F) ≠ 0 := letterVar_ne_zero _ _
    rw [norm_term _ hx, norm_term _ hx, W, W, max_self]
    refine max_le le_rfl (Real.exp_le_exp.mpr (add_le_add_right
      (mul_le_mul_of_nonpos_right hr ?_) _))
    simp
  intro J _ hJ
  rw [coeff_fromGlobal]
  change res ha hr hb (if J = ∅ then jetScalar i n else
    if J = {i} then (1 : Base F) else 0) = _
  by_cases e : J = {i} <;> simp [hJ, e]

variable (hd : DenseRange (fun z : A F ↦ scalar (tests F) z))

include hd in
/-- Global sections are dense on every piece crossing no threshold.
The approximation of the scalar may introduce other free coordinates,
which are removed by the descending induction in `dense_of_jets`. -/
theorem global_dense_on (ha : a ≤ l) (h : l ≤ r) (hb : r ≤ b) (hl : l < b)
    (hs : ∀ i, l ≤ s i → r ≤ s i) :
    DenseRange (fromGlobal (F := F) ha h hb hl) := by
  refine Interval.dense_of_jets _ (interval_contraction h hl hs) (freeJet_small ha h hb hl) ?_
  exact (res_dense ha h hb).comp hd (res_cont ha h hb)

include hd in
theorem global_dense_at (ha : a ≤ t) (ht : t < b) :
    DenseRange (fromGlobal (F := F) ha le_rfl ht.le ht) :=
  global_dense_on hd ha le_rfl ht.le ht fun _ hi ↦ hi

include hd in
/-- Both side restrictions to a cut have dense image. -/
theorem dense_at (ha : a ≤ l) (hl : l ≤ t) (hr : t ≤ r) (hb : r ≤ b) (ht : t < b) :
    DenseRange (restrict (F := F) hl le_rfl hr ht) := by
  apply DenseRange.of_comp (g := fromGlobal ha (hl.trans hr) hb (hl.trans_lt ht))
  rw [show (restrict hl le_rfl hr ht ∘ fromGlobal (F := F) ha (hl.trans hr) hb
    (hl.trans_lt ht)) = fromGlobal (ha.trans hl) le_rfl ht.le ht from
      funext (restrict_fromGlobal ha hl hr hb ht)]
  exact global_dense_at hd _ _

include hd in
/-- The shift on the left side of a rational cut uses the monomial
`π^H T^D` when `t D = H`. -/
theorem left_endpoint (ha : a ≤ l) (hl : l < t) (ht : t < b)
    (H : ℤ) (D : ℕ) (hD : 0 < D) (he : t * D = (H : ℝ)) :
    Patching.Endpoint (restrict (F := F) hl.le le_rfl le_rfl ht) := by
  obtain ⟨hpos, hlt, hone, hdecay⟩ := left_decay (k := Residue F) hl H D hD he
  let i : Exp := (H, D)
  exact (compatible hl.le le_rfl le_rfl ht).endpoint
    (dense_at hd ha hl.le le_rfl ht.le ht) (res_le _ _ _)
    (term i 1) (term (-i) 1) (fun j _ ↦ inner_term _ _ j) (fun j _ ↦ inner_term _ _ j)
    (by rw [term_mul, neg_add_cancel, one_mul, term_one]) hone.le _ hpos.le hlt hdecay

include hd in
/-- On the right use the inverse shift, including when the outer endpoint is b. -/
theorem right_endpoint (ha : a ≤ t) (hr : t < r) (hb : r ≤ b)
    (H : ℤ) (D : ℕ) (hD : 0 < D) (he : t * D = (H : ℝ)) :
    Patching.Endpoint (restrict (F := F) le_rfl le_rfl hr.le (hr.trans_le hb)) := by
  obtain ⟨hpos, hlt, hone, hdecay⟩ := right_decay (k := Residue F) hr H D hD he
  let i : Exp := -(H, (D : ℤ))
  exact (compatible le_rfl le_rfl hr.le (hr.trans_le hb)).endpoint
    (dense_at hd ha le_rfl hr.le hb (hr.trans_le hb)) (res_le _ _ _)
    (term i 1) (term (-i) 1) (fun j _ ↦ inner_term _ _ j) (fun j _ ↦ inner_term _ _ j)
    (by rw [term_mul, neg_add_cancel, one_mul, term_one]) hone.le _ hpos.le hlt hdecay

include hd in
/-- The endpoint hypotheses used in patching hold simultaneously for
the two restrictions at any interior rational cut. -/
theorem rational_endpoints (ha : a ≤ l) (hb : r ≤ b) (q : ℚ) (hl : l < q) (hr : (q : ℝ) < r) :
    Patching.Endpoint (restrict (F := F) hl.le le_rfl le_rfl (hr.trans_le hb)) ∧
    Patching.Endpoint (restrict (F := F) le_rfl le_rfl hr.le (hr.trans_le hb)) := by
  have he : (q : ℝ) * q.den = (q.num : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_pos.ne')]
  exact ⟨left_endpoint hd ha hl (hr.trans_le hb) q.num q.den q.den_pos he,
    right_endpoint hd (ha.trans hl.le) hr hb q.num q.den q.den_pos he⟩

include hd in
/-- Forgetting the free coordinates leaves exactly the ordinary annulus
whenever each surviving derivative is contractive on the entire interval.
The isometric embedding has dense image because it contains restrictions
of the empty components of global sections. -/
theorem muted_ordinary (ha : a ≤ l) (h : l ≤ r) (hb : r ≤ b) (hl : l < b)
    (hs : ∀ i, l ≤ s i → r ≤ s i) :
    Isometry (scalar (Interval.mute (inner F h) (free hl))) ∧
    Function.Bijective (scalar (Interval.mute (inner F h) (free hl))) := by
  let G := inner F h
  let f := scalar (Interval.mute G (free hl))
  have hiso : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact (Interval.mute_norm (interval_contraction h hl hs) _).symm
  refine ⟨hiso, hiso.injective, ?_⟩
  have hd' := (res_dense ha h hb).comp hd (res_cont ha h hb)
  have hsub : Set.range (res ha h hb ∘ fun z : A F ↦ scalar (tests F) z) ⊆ Set.range f := by
    rintro _ ⟨z, rfl⟩
    exact ⟨Interval.retract G (free hl) (fromGlobal ha h hb hl z), Interval.part_empty _⟩
  intro x
  have hx := closure_mono hsub (hd' x)
  rw [hiso.isClosedEmbedding.isClosed_range.closure_eq] at hx
  exact hx

include hd in
/-- On a piece crossing no threshold it suffices to establish
noetherianity of the ordinary annulus. The finitely many free
infinitesimals are restored by a finite extension. -/
theorem noetherian_piece (ha : a ≤ l) (h : l ≤ r) (hb : r ≤ b) (hl : l < b)
    (hs : ∀ i, l ≤ s i → r ≤ s i) [IsNoetherianRing (SectionRing F l r)] :
    IsNoetherianRing ↥(piece F h hl) := by
  let G := inner F h
  let E := free hl
  let e := RingEquiv.ofBijective (scalar (Interval.mute G E)) (muted_ordinary hd ha h hb hl hs).2
  have : IsNoetherianRing (RingOf (Interval.mute G E)) :=
    isNoetherianRing_of_surjective _ _ e.symm.toRingHom e.symm.surjective
  let := (Interval.embed G E).toAlgebra
  have : Module.Finite (RingOf (Interval.mute G E)) ↥(piece F h hl) := Interval.embed_finite G E
  exact IsNoetherianRing.of_finite (RingOf (Interval.mute G E)) _

end ScottishThirty.Annulus
end
