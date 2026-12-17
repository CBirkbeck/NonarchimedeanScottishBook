module

public import LocalPerfectoid.Questions.Q30.Example
public import LocalPerfectoid.Questions.Q30.Cut
public import LocalPerfectoid.Questions.Q30.Glue

/-! # The derivative constraints on an arbitrary closed interval
We test a derivative at the left endpoint, where it is bounded for every
nonfree index. Faithfulness detects the same equation on every smaller
interval where that derivative is contractive. -/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open Graph Correction Radii UniformSpace
open scoped Classical

theorem map_diff {σ F B C : Type} [Field F] [CommRing B] [CommRing C]
    (r : Rational.RatField σ F →+* B) (r' : Rational.RatField σ F →+* C)
    (w : σ → B) (w' : σ → C) (f : B →+* C)
    (hr : ∀ a, f (r a) = r' a) (hw : ∀ i, f (w i) = w' i)
    (a : Rational.RatField σ F) : f (Rational.diff r w a) = Rational.diff r' w' a := by
  let g := algebraMap (MvPolynomial σ F) (Rational.RatField σ F)
  have hp (x : MvPolynomial σ F) : f (Rational.diff r w (g x)) = Rational.diff r' w' (g x) := by
    induction x using MvPolynomial.induction_on with
    | C a => simp [g, Rational.diff_C]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]
    | mul_X x j hx =>
      rw [map_mul, Rational.leibniz, map_add, map_mul, map_mul, hr, hr, hx, Rational.leibniz]
      simp only [g, Rational.diff_X, hw]
  obtain ⟨x, y, hy, he⟩ := IsFractionRing.div_surjective (MvPolynomial σ F) a
  have hgy : g y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp hy)
  have h : g x = a * g y := by rw [← he]; exact (div_mul_cancel₀ _ hgy).symm
  have hh := hp x
  rw [h, Rational.leibniz, Rational.leibniz, map_add, map_mul, map_mul, hr, hr, hp] at hh
  exact ((isUnit_iff_ne_zero.mpr hgy).map r').mul_left_cancel (add_left_cancel hh)

variable {F : Type} [Field F] {l r u v t : ℝ} {i : ℕ}

abbrev SectionRing (F : Type) [Field F] (l r : ℝ) := R (Residue F) l r

def tangent (l r : ℝ) (i : ℕ) : Residue F →+ SectionRing F l r :=
  derivative (unit (1, 0)) (unit (0, 1)) (c l r) i (s i)

theorem ev_c (hl : l ≤ t) (hr : t ≤ r) (x : Residue F) :
    ev hl hr (c l r x) = c t t x := ev_term hl hr 0 x

theorem ev_tangent (hl : l ≤ t) (hr : t ≤ r) (i : ℕ) (x : Residue F) :
    ev hl hr (tangent l r i x) = tangent t t i x := by
  unfold tangent derivative
  refine map_diff _ _ _ _ _ (ev_c hl hr) ?_ _
  intro j
  unfold extra
  split
  · have hp (d m : ℤ) : ev hl hr (power (unit (1, 0)) (unit (0, 1)) d m : SectionRing F l r) =
        power (unit (1, 0)) (unit (0, 1)) d m := by rw [power_eq, power_eq, ev_term]
    rw [map_value _ _ _ _ _ _ hp]
    have h : ev hl hr ∘ (c l r ∘ letterVar F i) = c t t ∘ letterVar F i :=
      funext (fun _ ↦ ev_c hl hr _)
    rw [h]
  exact map_zero _

theorem tangent_le (hi : t ≤ s i) (x : Residue F) : ‖tangent t t i x‖ ≤ 1 := by
  apply diff_bound _ _ (fun _ h ↦ const_norm h)
  intro j
  unfold extra
  split
  · exact inner_bound (fun _ ↦ const_le _) gauss hi _
  simp

theorem tangent_interval (hl : l ≤ r) (hi : r ≤ s i) (x : Residue F) :
    ‖tangent l r i x‖ ≤ 1 := by
  rw [endpoints hl, ev_tangent, ev_tangent]
  exact max_le (tangent_le (hl.trans hi) x) (tangent_le hi x)

def probe (hl : l ≤ t) (hr : t ≤ r) (hi : t ≤ s i) :
    SectionRing F l r →+ Fibre F t := D (tangent t t i) hl hr (tangent_le hi)

theorem probe_cont (hl : l ≤ t) (hr : t ≤ r) (hi : t ≤ s i) :
    Continuous (probe (F := F) hl hr hi) := D_cont ..

theorem probe_term (hl : l ≤ t) (hr : t ≤ r) (hi : t ≤ s i) (z : Exp) (x : Residue F) :
    probe hl hr hi (term z x) = term z 1 * tangent t t i x :=
  D_term (tangent t t i) hl hr (tangent_le hi) z x

theorem extension_cont (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r) (hi : v ≤ s i) :
    Continuous (dPoly (tangent u v i) : Poly (Residue F) l r →+ _) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by
    rw [one_mul]
    exact dPoly_interval _ hu huv hv (tangent_interval huv hi) x

def along (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r) (hi : v ≤ s i) :
    SectionRing F l r →+ SectionRing F u v :=
  (dPoly (tangent u v i)).extension (extension_cont hu huv hv hi)

theorem along_ev (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r) (hi : v ≤ s i)
    (h : u ≤ t) (h' : t ≤ v) (x : SectionRing F l r) :
    ev h h' (along hu huv hv hi x) = probe (hu.trans h) (h'.trans hv) (h'.trans hi) x := by
  have hc : Continuous (along (F := F) hu huv hv hi) := AddMonoidHom.continuous_extension _ _
  refine Completion.induction_on x (isClosed_eq ((ev_cont h h').comp hc)
    (probe_cont _ _ _)) ?_
  intro y
  induction y using poly_induction with
  | hz => simp
  | ha y z hy hz => rw [Completion.coe_add, map_add, map_add, map_add, hy, hz]
  | hm j a =>
    change ev h h' (along hu huv hv hi (term j a)) = probe _ _ _ (term j a)
    have eq : along hu huv hv hi (term j a) = term j 1 * tangent u v i a :=
      (AddMonoidHom.extension_coe _ (extension_cont hu huv hv hi) _).trans
        (dPoly_mono (tangent u v i) j a)
    rw [eq, map_mul, ev_term, ev_tangent, probe_term]

theorem probe_res (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r) (hi : u ≤ s i)
    (x : SectionRing F l r) :
    probe le_rfl huv hi (res hu huv hv x) = probe hu (huv.trans hv) hi x := by
  refine Completion.induction_on x (isClosed_eq
    ((probe_cont _ _ _).comp (res_cont hu huv hv)) (probe_cont _ _ _)) ?_
  intro y
  induction y using poly_induction with
  | hz => simp
  | ha y z hy hz => rw [Completion.coe_add, map_add, map_add, map_add, hy, hz]
  | hm j a =>
    change probe le_rfl huv hi (res hu huv hv (term j a)) = probe _ _ _ (term j a)
    rw [res_term, probe_term, probe_term]

/-- The face equation is independent of the chosen contractive test radius. -/
theorem equation_iff (hl : l ≤ t) (hr : t ≤ r) (hi : t ≤ s i)
    (x y : SectionRing F l r) :
    ev le_rfl (hl.trans hr) y = probe le_rfl (hl.trans hr) (hl.trans hi) x ↔
      ev hl hr y = probe hl hr hi x := by
  have h (z : SectionRing F l t) := (ev_inj (k := Residue F) le_rfl hl).eq_iff
    (a := res le_rfl hl hr y) (b := z)
  have h' (z : SectionRing F l t) := (ev_inj (k := Residue F) hl le_rfl).eq_iff
    (a := res le_rfl hl hr y) (b := z)
  have e := (h (along le_rfl hl hr hi x)).trans (h' (along le_rfl hl hr hi x)).symm
  rw [ev_res, ev_res, along_ev, along_ev] at e
  exact e

abbrev inner (F : Type) [Field F] (h : l ≤ r) : Tests (SectionRing F l r) where
  S _ := Fibre F l
  res _ := ev le_rfl h
  d i := if hi : l ≤ s i then probe le_rfl h hi else 0
  inj _ := ev_inj _ _
  cont _ := ev_cont _ _
  dc i := by
    split
    · exact probe_cont ..
    exact continuous_const
  rule i x y := by
    split
    · exact D_rule _ _ _ _ (Rational.leibniz _ _) x y
    simp

def free (hl : l < b) : Finset ℕ := (finite_free hl).toFinset

theorem active (hl : l < b) : i ∉ free hl ↔ l ≤ s i := by
  simp [free]

abbrev piece (F : Type) [Field F] (h : l ≤ r) (hl : l < b) :=
  Interval.ring (inner F h) (free hl)

theorem equation_res (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r) (hi : u ≤ s i)
    (x y : SectionRing F l r) :
    (inner F (hu.trans (huv.trans hv))).res i y =
        (inner F (hu.trans (huv.trans hv))).d i x ↔
      (inner F huv).res i (res hu huv hv y) = (inner F huv).d i (res hu huv hv x) := by
  change ev le_rfl (hu.trans (huv.trans hv)) y = (if h : l ≤ s i then probe le_rfl
    (hu.trans (huv.trans hv)) h else 0) x ↔
    ev le_rfl huv (res hu huv hv y) = (if h : u ≤ s i then probe le_rfl huv h else 0)
    (res hu huv hv x)
  rw [dite_eq_left (hu.trans hi), dite_eq_left hi, ev_res, probe_res]
  exact equation_iff hu (huv.trans hv) hi x y

theorem compatible (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r) (hb : u < b) :
    Interval.Respects (inner F (hu.trans (huv.trans hv))) (free (hu.trans_lt hb))
      (inner F huv) (free hb) (res hu huv hv) where
  cont := res_cont ..
  free := by
    intro i hi
    by_contra hn
    exact (active _).mpr (hu.trans ((active _).mp hn)) hi
  equation i hi x y := (equation_res hu huv hv ((active _).mp hi) x y).mp

abbrev restrict (hu : l ≤ u) (huv : u ≤ v) (hv : v ≤ r) (hb : u < b) :=
  (compatible (F := F) hu huv hv hb).restrict

theorem global_piece :
    piece F a_le_b ((a_lt_s 0).trans (s_lt_b 0)) = Interval.ring (tests F) ∅ := by
  apply SetLike.ext
  intro x
  have h (i : ℕ) (y z : Base F) :
      (inner F a_le_b).res i z = (inner F a_le_b).d i y ↔ (tests F).res i z = (tests F).d i y := by
    change ev le_rfl a_le_b z = (if h : a ≤ s i then probe le_rfl a_le_b h else 0) y ↔ _
    rw [dite_eq_left (a_lt_s i).le]
    exact equation_iff (a_lt_s i).le (s_lt_b i).le le_rfl y z
  constructor
  · intro hx i _ J hJ
    exact (h i _ _).mp (hx i ((active _).mpr (a_lt_s i).le) J hJ)
  · intro hx i _ J hJ
    exact (h i _ _).mpr (hx i (Finset.notMem_empty _) J hJ)

theorem pieces_isometry (hl : l ≤ t) (hr : t ≤ r) (ht : t < b) :
    Isometry (fun x : piece F (hl.trans hr) (hl.trans_lt ht) ↦
      (restrict le_rfl hl hr (hl.trans_lt ht) x, restrict hl hr le_rfl ht x)) :=
  Interval.isometry (compatible le_rfl hl hr (hl.trans_lt ht)) (compatible hl hr le_rfl ht)
  (norm_cut hl hr)

theorem pieces_glue (hl : l ≤ t) (hr : t ≤ r) (ht : t < b)
    (x : piece F hl (hl.trans_lt ht)) (y : piece F hr ht)
    (h : restrict hl le_rfl le_rfl ht x = restrict le_rfl le_rfl hr ht y) :
    ∃ z : piece F (hl.trans hr) (hl.trans_lt ht),
      restrict le_rfl hl hr (hl.trans_lt ht) z = x ∧ restrict hl hr le_rfl ht z = y := by
  exact Interval.glue (compatible le_rfl hl hr (hl.trans_lt ht)) (compatible hl hr le_rfl ht)
    (compatible hl le_rfl le_rfl ht) (compatible le_rfl le_rfl hr ht) (norm_cut hl hr)
    (glue hl hr) (fun i hi a b ↦
      (equation_res le_rfl hl hr ((active _).mp hi) a b).mpr) x y h

end ScottishThirty.Annulus
end
