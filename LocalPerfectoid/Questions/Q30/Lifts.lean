module

public import LocalPerfectoid.Questions.Q30.Local
public import LocalPerfectoid.Questions.Q30.Expansion

/-!
# Corrected terms in the graph of an interval

The scalar Laurent factor has derivative zero. The factor at each index
carries one derivative coordinate. Disjointness gives all mixed equations
for their product. Every coordinate involving an index already free at the
cut vanishes, including on the left where this requires exact cancellation.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Annulus
open Correction Graph Radii Filter Topology
open scoped ZeroAtInfty

variable {F : Type} [Field F] {l r u t : ℝ} {i : ℕ}

/-- The ordinary multiplier of the mixed product. -/
def liftPower (l r : ℝ) (d m : ℤ) (p : ℕ) (z : Residue F) : SectionRing F l r :=
  power (unit (1, 0)) (unit (0, 1)) d m * c l r (z ^ p)

/-- One pair of coefficients at each index, with a correction chosen
according to the sign of the Laurent exponent. -/
def liftPair (F : Type) [Field F] (l r t : ℝ) (H : ℕ → ℤ) (D : ℕ → ℕ) (m : ℤ)
    (f : ℕ → Word) (i : ℕ) : SectionRing F l r × SectionRing F l r :=
  factor (unit (1, 0)) (unit (0, 1)) (c l r ∘ letterVar F i)
    (decide (0 ≤ m)) (s i) t (H i) (D i) (f i)

section Probe
variable (hl : l ≤ u) (hr : u ≤ r) (hi : u ≤ s i)

theorem probe_mul (x y : SectionRing F l r) :
    probe hl hr hi (x * y) = ev hl hr x * probe hl hr hi y + ev hl hr y * probe hl hr hi x := by
  rw [mul_comm (ev hl hr y)]
  exact D_rule _ _ _ _ (Rational.leibniz _ _) x y

theorem probe_c (z : Residue F) : probe hl hr hi (c l r z) = tangent u u i z := by
  change probe hl hr hi (term 0 z) = _
  rw [probe_term, term_one, one_mul]

theorem ev_power (d m : ℤ) :
    ev hl hr (power (unit (1, 0)) (unit (0, 1)) d m : SectionRing F l r) =
      power (unit (1, 0)) (unit (0, 1)) d m := by
  rw [power_eq, power_eq, ev_term]

theorem probe_power (d m : ℤ) :
    probe hl hr hi (power (unit (1, 0)) (unit (0, 1)) d m : SectionRing F l r) = 0 := by
  rw [power_eq, probe_term]
  have hone : tangent u u i (1 : Residue F) = 0 := by
    unfold tangent derivative
    simpa using Rational.diff_C (c (k := Residue F) u u)
      (extra (unit (1, 0)) (unit (0, 1)) (c u u) i (s i)) (1 : F)
  rw [hone, mul_zero]

theorem probe_liftPower (d m : ℤ) (p : ℕ) [CharP F p] (z : Residue F) :
    probe hl hr hi (liftPower l r d m p z) = 0 := by
  rw [liftPower, probe_mul, probe_power, probe_c, mul_zero, add_zero]
  unfold tangent derivative
  rw [diff_pow_zero, mul_zero]

theorem probe_liftPair (H : ℕ → ℤ) (D : ℕ → ℕ) (m : ℤ) (f : ℕ → Word)
    (hH : s i < t → s i * D i < H i) (hm : m < 0 → t ≤ u) :
    probe hl hr hi (liftPair F l r t H D m f i).1 =
      ev hl hr (liftPair F l r t H D m f i).2 := by
  refine factor_rule _ _ _ (unit (1, 0)) (unit (0, 1)) _ _ (probe_mul hl hr hi)
    (ev_power hl hr) (probe_power hl hr hi) ?_ _ _ _ _ _ hH ?_
  · intro x
    have he : ev hl hr ∘ (c l r ∘ letterVar F i) = c u u ∘ letterVar F i :=
      funext (fun _ ↦ ev_c hl hr _)
    rw [he, Function.comp_apply, probe_c]
    exact derivative_symbol ..
  · intro hst
    apply decide_eq_true
    exact le_of_not_gt fun h ↦ hst.not_ge ((hm h).trans hi)

theorem probe_liftPair_off (t : ℝ) (H : ℕ → ℤ) (D : ℕ → ℕ) (m : ℤ) (f : ℕ → Word)
    (j : ℕ) (hji : j ≠ i) :
    probe hl hr hi (liftPair F l r t H D m f j).1 = 0 ∧
      probe hl hr hi (liftPair F l r t H D m f j).2 = 0 := by
  refine factor_off _ _ _ _ _ (probe_mul hl hr hi) (probe_power hl hr hi) ?_ _ _ _ _ _ _
  intro x
  rw [Function.comp_apply, probe_c]
  exact derivative_off _ _ _ _ hji _

end Probe
section Lift
local instance : TopologicalSpace (Finset ℕ) := ⊥
local instance : DiscreteTopology (Finset ℕ) := ⟨rfl⟩

/-- A mixed product has support in the powerset of the active indices. -/
def mixedAmbient {A : Type} [NormedCommRing A]
    (a : A) (E : Finset ℕ) (g : ℕ → A × A) : Ambient A :=
  show Family A from
    { toFun := mixed a E g
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [cocompact_eq_cofinite]
        apply tendsto_const_nhds.congr'
        change ∀ᶠ J in cofinite, 0 = mixed a E g J
        rw [eventually_cofinite]
        refine E.powerset.finite_toSet.subset ?_
        intro J hJ
        apply Finset.mem_powerset.mpr
        by_contra h
        exact hJ (by simp [mixed, h]) }

variable (hl : l ≤ r) (hlb : l < b) (H : ℕ → ℤ) (D : ℕ → ℕ)
    (hH : ∀ i, s i < t → s i * D i < H i)
    (p : ℕ) [CharP F p] (z : Residue F) (E : Finset ℕ) (f : ℕ → Word)
    (d m : ℤ) (hm : m < 0 → t ≤ l)

/-- The corrected term is in the interval graph. For a negative exponent
only the right side is allowed, since the old free indices are suppressed. -/
def corrected : piece F hl hlb := by
  refine ⟨mixedAmbient (liftPower l r d m p z) E (liftPair F l r t H D m f), ?_⟩
  intro i hi J hJ
  have hi' := (active hlb).mp hi
  change ev le_rfl hl (mixed _ _ _ (insert i J)) =
    (if h : l ≤ s i then probe le_rfl hl h else 0) (mixed _ _ _ J)
  rw [dite_eq_left hi']
  exact (mixed_rule _ _ (probe_mul le_rfl hl hi') (probe_liftPower le_rfl hl hi' d m p z)
    E _ i (probe_liftPair le_rfl hl hi' H D m f (hH i) hm)
    (probe_liftPair_off le_rfl hl hi' t H D m f) J hJ).symm

theorem corrected_coeff (J : Finset ℕ) :
    Ambient.coeff (corrected hl hlb H D hH p z E f d m hm).val J =
      mixed (liftPower l r d m p z) E (liftPair F l r t H D m f) J := rfl

/-- Any nonempty coefficient containing a free index of the cut vanishes. -/
theorem corrected_free {J : Finset ℕ} (hi : i ∈ J) (hs : s i < t) :
    Ambient.coeff (corrected hl hlb H D hH p z E f d m hm).val J = 0 := by
  rw [corrected_coeff, mixed]
  split
  · rename_i h
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (h hi) ?_)
    simp [hi, liftPair, factor, hs]
  · rfl

omit [CharP F p] in
theorem ev_liftPair (hu : l ≤ u) (hv : u ≤ r) (i : ℕ) :
    (ev hu hv (liftPair F l r t H D m f i).1, ev hu hv (liftPair F l r t H D m f i).2) =
      liftPair F u u t H D m f i := by
  have he : ev hu hv ∘ (c l r ∘ letterVar F i) = c u u ∘ letterVar F i :=
    funext (fun _ ↦ ev_c hu hv _)
  have hm := map_value (s := s i) _ _ (c l r ∘ letterVar F i) _ _
    (ev hu hv) (ev_power hu hv)
  simp only [liftPair, factor, Correction.change, Word.eval, map_sub, apply_ite (ev hu hv),
    map_mul, map_zero, ev_power, map_list_prod, List.map_map, he, hm, Function.comp_apply, ev_c]

theorem ev_corrected (hu : l ≤ u) (hv : u ≤ r) (J : Finset ℕ) :
    ev hu hv (Ambient.coeff (corrected hl hlb H D hH p z E f d m hm).val J) =
      mixed (liftPower u u d m p z) E (liftPair F u u t H D m f) J := by
  rw [corrected_coeff, mixed, mixed]
  by_cases h : J ⊆ E
  · rw [ite_eq_left h, ite_eq_left h, map_mul, map_prod]
    congr 1
    · rw [liftPower, liftPower, map_mul, ev_power, ev_c]
    · apply Finset.prod_congr rfl
      intro j _
      have he := ev_liftPair (F := F) (t := t) H D f m hu hv j
      by_cases hj : j ∈ J
      · rw [ite_eq_left hj, ite_eq_left hj]; exact congrArg Prod.snd he
      · rw [ite_eq_right hj, ite_eq_right hj]; exact congrArg Prod.fst he
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

end Lift

theorem raw_term (t : ℝ) (p : ℕ) (z : Residue F) (E : Finset ℕ) (f : ℕ → Word)
    (d m : ℤ) :
    (term (d, m) (z ^ p * ∏ i ∈ E, (f i).eval (letterVar F i)) : Fibre F t) =
      liftPower t t d m p z * ∏ i ∈ E, (f i).eval (c t t ∘ letterVar F i) := by
  rw [term_const, map_mul, map_prod, liftPower, power_eq, mul_assoc]
  simp only [Word.eval, map_list_prod, List.map_map]

/-- Uniform estimates on actual elements of the graph on either side.
The constants depend only on the cut. The error estimate tests the scalar
component, and `corrected_free` handles every other free component. -/
theorem corrected_bounds (htb : t < b) (ht : ∀ i, t ≠ s i) :
    ∃ (H : ℕ → ℤ) (D : ℕ → ℕ) (hH : ∀ i, s i < t → s i * D i < H i)
      (M δ : ℝ), 0 < M ∧ 0 < δ ∧ δ < 1 ∧
      ∀ {F : Type} [Field F] (p : ℕ) [CharP F p] {l r : ℝ}
        (hl : l ≤ r) (hlb : l < b) (h₁ : l ≤ t) (h₂ : t ≤ r)
        (z : Residue F) (E : Finset ℕ) (f : ℕ → Word) (d m : ℤ)
        (hm : m < 0 → t ≤ l),
        (∀ u, l ≤ u → u ≤ r → if 0 ≤ m then a ≤ u ∧ u ≤ t else t ≤ u ∧ u ≤ b) →
        let x := corrected hl hlb H D hH p z E f d m hm
        let w := Real.exp (t * m - d)
        ‖x‖ ≤ M * w ∧
        ‖term (d, m) (z ^ p * ∏ i ∈ E, (f i).eval (letterVar F i)) -
          ev h₁ h₂ (Ambient.coeff x.val ∅)‖ ≤ δ * w := by
  obtain ⟨H, D, M, δ, hM, hδ, hδ', _, hH, _, h⟩ := uniform_term htb ht
  refine ⟨H, D, hH, M, δ, hM, hδ, hδ', ?_⟩
  intro F _ p _ l r hl hlb h₁ h₂ z E f d m hm hside x w
  have he (u : ℝ) := h (R := Fibre F u) (unit (1, 0)) (unit (0, 1))
    (fun i ↦ c u u ∘ letterVar F i) (fun _ _ ↦ const_le _) E f d m
    (c u u (z ^ p)) (const_le _)
  constructor
  · apply Ambient.norm_le x.val
    intro J
    have hg (u : ℝ) (hu : l ≤ u) (hv : u ≤ r) :
        ‖ev hu hv (Ambient.coeff x.val J)‖ ≤ M * w := by
      unfold x
      rw [ev_corrected, mixed]
      split
      · exact (he u).2 u (hside u hu hv) gauss J
      · rw [norm_zero]
        exact mul_nonneg hM.le (Real.exp_pos _).le
    rw [endpoints hl]
    exact max_le (hg l le_rfl hl) (hg r hl le_rfl)
  · unfold x
    rw [ev_corrected, raw_term]
    simp only [mixed, Finset.empty_subset, ↓reduceIte, Finset.notMem_empty]
    exact (he t).1 gauss

end ScottishThirty.Annulus
end
