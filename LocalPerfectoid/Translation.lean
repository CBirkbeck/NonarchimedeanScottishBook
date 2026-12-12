module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Order.WellFoundedSet
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Algebra.Ultra
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Bounded division in translated complexes (Scottish Book, Problem 32)

This file proves an operator argument from Sections 1 and 2 of the proposed proof.
We work with a pair of consecutive differentials between normed spaces. Approximate
division on leading coordinates is corrected by a geometric series. The defect of
exactness is then an idempotent on the entire middle space, avoiding choices of a
basis for the complementary subspace.

The main local statement is `Shifts.eventually_exact_closed`. It treats a
varying family of coefficient rings via a filter of neighbourhoods. Supporting
lemmas prove finite generation of leading positions in each component,
approximation of their witnesses in a dense set, stability of finite shift sums
under composition, and a uniform truncation estimate for geometric series.

`translate_then_evaluate` handles the passage from a translated resolution
to local solutions. `laurent_quotient_exact` covers the algebraic base change
used in Section 3. Constructing all the analytic input on rational localisations
and applying acyclicity to glue local primitives remain separate problems.
-/

@[expose] public section

noncomputable section

open Filter

namespace LocalPerfectoid.ScottishBook.Translation

variable {𝕜 A E B L M : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup A] [NormedAddCommGroup E] [NormedAddCommGroup B]
    [NormedAddCommGroup L] [NormedAddCommGroup M]
    [NormedSpace 𝕜 A] [NormedSpace 𝕜 E] [NormedSpace 𝕜 B]
    [NormedSpace 𝕜 L] [NormedSpace 𝕜 M]

/-- Correct an approximate right inverse by a geometric series in the Banach
algebra of endomorphisms of the target. -/
def correct (p : E →L[𝕜] L) (H : L →L[𝕜] E) : L →L[𝕜] E :=
  H.comp (Ring.inverse (p.comp H))

theorem correct_apply [CompleteSpace L] (p : E →L[𝕜] L) (H : L →L[𝕜] E)
    (h : ‖1 - p.comp H‖ < 1) (z : L) : p (correct p H z) = z := by
  have hu : IsUnit (p.comp H) := by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h
  exact congrArg (fun a : L →L[𝕜] L => a z) (Ring.mul_inverse_cancel _ hu)

/-- Consecutive differentials `A → E → B`, leading coordinate projections to `L`
and `M`, and two approximate bounded division maps. -/
structure Block (𝕜 A E B L M : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup A] [NormedAddCommGroup E] [NormedAddCommGroup B]
    [NormedAddCommGroup L] [NormedAddCommGroup M]
    [NormedSpace 𝕜 A] [NormedSpace 𝕜 E] [NormedSpace 𝕜 B]
    [NormedSpace 𝕜 L] [NormedSpace 𝕜 M] where
  f : A →L[𝕜] E
  g : E →L[𝕜] B
  chain : ∀ a, g (f a) = 0
  P : E →L[𝕜] L
  R : B →L[𝕜] M
  H : L →L[𝕜] A
  J : M →L[𝕜] E
  errH : ‖1 - (P.comp f).comp H‖ < 1
  errJ : ‖1 - (R.comp g).comp J‖ < 1

namespace Block

variable (D : Block 𝕜 A E B L M)

/-- Corrected preimages of leading coordinates. -/
def leftSolve : E →L[𝕜] A := (correct (D.P.comp D.f) D.H).comp D.P

/-- Corrected preimages one degree lower. -/
def rightSolve : B →L[𝕜] E := (correct (D.R.comp D.g) D.J).comp D.R

/-- Removing the leading part of the incoming image. -/
def Q : E →L[𝕜] E := 1 - D.f.comp D.leftSolve

theorem Q_apply (z : E) : D.Q z = z - D.f (D.leftSolve z) := rfl

theorem g_Q (z : E) : D.g (D.Q z) = D.g z := by
  rw [Q_apply, map_sub, D.chain, sub_zero]

theorem P_Q [CompleteSpace L] (z : E) : D.P (D.Q z) = 0 := by
  rw [Q_apply, map_sub]
  exact sub_eq_zero.mpr (correct_apply _ _ D.errH (D.P z)).symm

theorem R_g_solve [CompleteSpace M] (z : B) :
    D.R (D.g (D.rightSolve z)) = D.R z :=
  correct_apply _ _ D.errJ _

/-- The projection onto the part undetected by both leading coordinate tests. -/
def defect : E →L[𝕜] E := D.Q.comp (1 - D.rightSolve.comp D.g)

theorem defect_apply (z : E) :
    D.defect z = D.Q (z - D.rightSolve (D.g z)) := rfl

theorem P_defect [CompleteSpace L] (z : E) : D.P (D.defect z) = 0 :=
  D.P_Q _

theorem R_g_defect [CompleteSpace M] (z : E) : D.R (D.g (D.defect z)) = 0 := by
  rw [defect_apply, g_Q, map_sub, map_sub, R_g_solve, sub_self]

theorem defect_fixed (z : E) (hP : D.P z = 0) (hR : D.R (D.g z) = 0) :
    D.defect z = z := by
  have hl : D.leftSolve z = 0 := by rw [leftSolve, ContinuousLinearMap.comp_apply, hP, map_zero]
  have hr : D.rightSolve (D.g z) = 0 := by
    rw [rightSolve, ContinuousLinearMap.comp_apply, hR, map_zero]
  rw [defect_apply, hr, sub_zero, Q_apply, hl, map_zero, sub_zero]

section
variable [CompleteSpace L] [CompleteSpace M]

theorem defect_idempotent : D.defect * D.defect = D.defect :=
  ContinuousLinearMap.ext (fun z => D.defect_fixed _ (D.P_defect z) (D.R_g_defect z))

/-- At the field point every nonzero image has a leading term. Consequently
exactness there annihilates the entire defect. -/
theorem defect_at_point (hex : Function.Exact D.f D.g)
    (hf : ∀ a, D.P (D.f a) = 0 → D.f a = 0)
    (hg : ∀ z, D.R (D.g z) = 0 → D.g z = 0) : D.defect = 0 := by
  apply ContinuousLinearMap.ext
  intro z
  have hz := D.P_defect z
  obtain ⟨a, ha⟩ := (hex _).mp (hg _ (D.R_g_defect z))
  rw [← ha] at hz
  exact ha.symm.trans (hf a hz)

/-- A contracting idempotent has zero range. No completeness of the middle
space is needed. -/
theorem defect_zero (h : ‖D.defect‖ < 1) : D.defect = 0 := by
  by_contra hn
  have hl := mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hn)
  rw [one_mul] at hl
  exact hl.not_ge (calc
    ‖D.defect‖ = ‖D.defect * D.defect‖ := congrArg norm D.defect_idempotent.symm
    _ ≤ _ := norm_mul_le _ _)

end

/-- The incoming differential admits a continuous linear section on cycles. -/
theorem solve_cycle (h : D.defect = 0) (z : E) (hz : D.g z = 0) :
    D.f (D.leftSolve z) = z := by
  have e : D.defect z = 0 := by rw [h]; rfl
  rw [defect_apply, hz, map_zero, sub_zero, Q_apply] at e
  exact (sub_eq_zero.mp e).symm

/-- The outgoing image is the fixed space of a bounded projection. -/
theorem solve_image (h : D.defect = 0) (z : E) :
    D.g (D.rightSolve (D.g z)) = D.g z := by
  have e : D.g (D.defect z) = 0 := by rw [h]; exact map_zero D.g
  rw [defect_apply, g_Q, map_sub] at e
  exact (sub_eq_zero.mp e).symm

theorem exact_closed_of_zero (h : D.defect = 0) :
    Function.Exact D.f D.g ∧ IsClosed (Set.range D.f) ∧ IsClosed (Set.range D.g) := by
  have hex : Function.Exact D.f D.g := by
    intro z
    refine ⟨fun hz => ⟨D.leftSolve z, D.solve_cycle h z hz⟩, ?_⟩
    rintro ⟨a, rfl⟩
    exact D.chain _
  have hr : Set.range D.f = {z | D.g z = 0} := Set.ext (fun z => (hex z).symm)
  have hs : Set.range D.g = {z | D.g (D.rightSolve z) = z} := by
    ext z
    refine ⟨?_, fun hz => ⟨_, hz⟩⟩
    rintro ⟨u, rfl⟩
    exact D.solve_image h u
  refine ⟨hex, ?_, ?_⟩
  · rw [hr]
    exact isClosed_eq D.g.continuous continuous_const
  · rw [hs]
    exact isClosed_eq (D.g.continuous.comp D.rightSolve.continuous) continuous_id

theorem exact_closed [CompleteSpace L] [CompleteSpace M] (h : ‖D.defect‖ < 1) :
    Function.Exact D.f D.g ∧ IsClosed (Set.range D.f) ∧ IsClosed (Set.range D.g) :=
  D.exact_closed_of_zero (D.defect_zero h)

end Block

section Weights

variable {I Γ R : Type*} [NormedRing R] {w : I → ℝ}

/-- Coordinates of a weighted Gauss space, with dense polynomials.
Here `I` includes the free-module index as well as the monomial exponent. -/
structure Coordinates (E R : Type*) [NormedAddCommGroup E] [NormedRing R]
    (I : Type*) (w : I → ℝ) where
  mono : I → R → E
  coeff : E → I → R
  norm_mono : ∀ i b, ‖mono i b‖ = ‖b‖ * w i
  coeff_bound : ∀ z i, ‖coeff z i‖ * w i ≤ ‖z‖
  norm_le : ∀ z (c : ℝ), 0 ≤ c → (∀ i, ‖coeff z i‖ * w i ≤ c) → ‖z‖ ≤ c
  coeff_poly : ∀ (s : Finset I) (v : I → R), ∀ i ∈ s,
    coeff (∑ j ∈ s, mono j (v j)) i = v i
  dense : Dense {z | ∃ (s : Finset I) (v : I → R), z = ∑ i ∈ s, mono i (v i)}

/-- In an ultrametric target an operator bound on individual monomials extends
to arbitrary convergent series, without a loss depending on the number of terms. -/
theorem Coordinates.opNorm_le [IsUltrametricDist B] (C : Coordinates E R I w)
    (T : E →L[𝕜] B) {c : ℝ} (hc : 0 ≤ c)
    (hm : ∀ i b, ‖T (C.mono i b)‖ ≤ c * ‖C.mono i b‖) : ‖T‖ ≤ c := by
  apply T.opNorm_le_bound hc
  have hcl : IsClosed {z : E | ‖T z‖ ≤ c * ‖z‖} :=
    isClosed_le T.continuous.norm (continuous_norm.const_mul _)
  refine fun z => closure_minimal ?_ hcl (C.dense z)
  rintro _ ⟨s, v, rfl⟩
  change ‖T (∑ i ∈ s, C.mono i (v i))‖ ≤ c * ‖∑ i ∈ s, C.mono i (v i)‖
  rw [map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc (norm_nonneg _))
  intro i hi
  refine (hm _ _).trans (mul_le_mul_of_nonneg_left ?_ hc)
  have h := C.coeff_bound (∑ j ∈ s, C.mono j (v j)) i
  rwa [C.norm_mono, ← C.coeff_poly s v i hi]

/-- A finite collection of masked shifts. The entry at row `j`, column `i` is the
sum of exactly the coefficients indexed by `mask i j`. The ratio of the weights
depends only on a contributing shift, never on the input exponent. -/
structure Shifts (I Γ : Type*) (w : I → ℝ) where
  mask : I → I → Finset Γ
  ratio : Γ → ℝ
  weight_pos : ∀ i, 0 < w i
  ratio_pos : ∀ γ, 0 < ratio γ
  weight : ∀ i j, ∀ γ ∈ mask i j, w j = ratio γ * w i

namespace Shifts

variable (S : Shifts I Γ w)

/-- The coefficient formula for a finite shift approximant. The same masks
will be used at the point and on smaller neighbourhoods. -/
def Represents (C : Coordinates E R I w) (a : Γ → R) (T : E →L[𝕜] E) : Prop :=
  ∀ i j b, C.coeff (T (C.mono i b)) j = (∑ γ ∈ S.mask i j, a γ) * b

/-- The norm bound at the point controls every occurring scalar sum, including
any cancellations between shifts that land on the same output term. -/
theorem entry_le [NormOneClass R] {C : Coordinates E R I w} {a : Γ → R}
    {T : E →L[𝕜] E} (h : S.Represents C a T) (i j : I) (γ : Γ)
    (hγ : γ ∈ S.mask i j) : ‖∑ k ∈ S.mask i j, a k‖ * S.ratio γ ≤ ‖T‖ := by
  have he := (C.coeff_bound (T (C.mono i 1)) j).trans (T.le_opNorm _)
  rw [h, mul_one, C.norm_mono, norm_one, one_mul, S.weight i j γ hγ, ← mul_assoc] at he
  exact le_of_mul_le_mul_right he (S.weight_pos i)

/-- Entry bounds recover an operator-norm estimate on the whole space. -/
theorem norm_le [IsUltrametricDist E] {C : Coordinates E R I w} {a : Γ → R}
    {T : E →L[𝕜] E} (h : S.Represents C a T) {c : ℝ} (hc : 0 ≤ c)
    (hentry : ∀ i j, ∀ γ ∈ S.mask i j, ‖∑ k ∈ S.mask i j, a k‖ * S.ratio γ ≤ c) :
    ‖T‖ ≤ c := by
  apply C.opNorm_le T hc
  intro i b
  apply C.norm_le _ _ (mul_nonneg hc (norm_nonneg _))
  intro j
  rw [h]
  by_cases hne : (S.mask i j).Nonempty
  · obtain ⟨γ, hγ⟩ := hne
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (S.weight_pos j).le).trans ?_
    rw [C.norm_mono, S.weight i j γ hγ, ← mul_assoc, mul_assoc _ ‖b‖,
      mul_comm ‖b‖, ← mul_assoc, mul_assoc _ ‖b‖]
    exact mul_le_mul_of_nonneg_right (hentry i j γ hγ)
      (mul_nonneg (norm_nonneg _) (S.weight_pos _).le)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, zero_mul,
      norm_zero, zero_mul]
    exact mul_nonneg hc (norm_nonneg _)

variable {X : Type*} {l : Filter X} {R' E' : X → Type*}
    [∀ x, NormedRing (R' x)] [∀ x, NormedAddCommGroup (E' x)]
    [∀ x, NormedSpace 𝕜 (E' x)] [∀ x, IsUltrametricDist (E' x)]

/-- Only finitely many comparisons of scalar norms are needed even when there
are infinitely many columns. We use a filter of shrinking neighbourhoods, so the
coefficient rings and the normed spaces are allowed to vary. -/
theorem eventually_norm_le [Fintype Γ] [NormOneClass R]
    {C : Coordinates E R I w} {a : Γ → R} {T : E →L[𝕜] E}
    (h : S.Represents C a T)
    {C' : ∀ x, Coordinates (E' x) (R' x) I w} {a' : ∀ x, Γ → R' x}
    {T' : ∀ x, E' x →L[𝕜] E' x} (h' : ∀ x, S.Represents (C' x) (a' x) (T' x))
    (hcoeff : ∀ s : Finset Γ, ∀ b : ℝ, ‖∑ k ∈ s, a k‖ < b →
      ∀ᶠ x in l, ‖∑ k ∈ s, a' x k‖ < b)
    {c : ℝ} (ht : ‖T‖ < c) : ∀ᶠ x in l, ‖T' x‖ ≤ c := by
  have ha : ∀ᶠ x in l, ∀ (s : Finset Γ) (γ : Γ),
      (∃ i j, S.mask i j = s ∧ γ ∈ s) →
      ‖∑ k ∈ s, a' x k‖ * S.ratio γ ≤ c := by
    refine eventually_all.mpr fun s => eventually_all.mpr fun γ => ?_
    by_cases he : ∃ i j, S.mask i j = s ∧ γ ∈ s
    · obtain ⟨i, j, rfl, hγ⟩ := he
      have hx := (S.entry_le h i j γ hγ).trans_lt ht
      exact (hcoeff _ _ ((lt_div_iff₀ (S.ratio_pos γ)).mpr hx)).mono fun _ hx' _ =>
        ((lt_div_iff₀ (S.ratio_pos γ)).mp hx').le
    · exact Eventually.of_forall fun _ he' => (he he').elim
  exact ha.mono fun x hx =>
    S.norm_le (h' x) ((norm_nonneg _).trans ht.le)
      fun i j γ hγ => hx _ γ ⟨i, j, rfl, hγ⟩

/-- Main local operator theorem. Suppose the field complex is exact and the
chosen leading coordinates detect both images. A finite-shift approximation
of the defect at the point and on neighbourhoods, with scalar specialisation
preserving strict bounds, implies eventual exactness with both images closed.

The hypothesis on the approximation error uses any fixed positive margin with
`ε < δ` and `ε + δ < 1`. For example one can take `ε = 1/4` and `δ = 1/2`. -/
theorem eventually_exact_closed [Fintype Γ] [NormOneClass R]
    [CompleteSpace L] [CompleteSpace M]
    {A' B' L' M' : X → Type*}
    [∀ x, NormedAddCommGroup (A' x)] [∀ x, NormedSpace 𝕜 (A' x)]
    [∀ x, NormedAddCommGroup (B' x)] [∀ x, NormedSpace 𝕜 (B' x)]
    [∀ x, NormedAddCommGroup (L' x)] [∀ x, NormedSpace 𝕜 (L' x)] [∀ x, CompleteSpace (L' x)]
    [∀ x, NormedAddCommGroup (M' x)] [∀ x, NormedSpace 𝕜 (M' x)] [∀ x, CompleteSpace (M' x)]
    (D : Block 𝕜 A E B L M)
    (D' : ∀ x, Block 𝕜 (A' x) (E' x) (B' x) (L' x) (M' x))
    (hex : Function.Exact D.f D.g)
    (hf : ∀ z, D.P (D.f z) = 0 → D.f z = 0)
    (hg : ∀ z, D.R (D.g z) = 0 → D.g z = 0)
    {C : Coordinates E R I w} {a : Γ → R} {T : E →L[𝕜] E}
    (h : S.Represents C a T)
    {C' : ∀ x, Coordinates (E' x) (R' x) I w} {a' : ∀ x, Γ → R' x}
    {T' : ∀ x, E' x →L[𝕜] E' x} (h' : ∀ x, S.Represents (C' x) (a' x) (T' x))
    (hcoeff : ∀ s : Finset Γ, ∀ b : ℝ, ‖∑ k ∈ s, a k‖ < b →
      ∀ᶠ x in l, ‖∑ k ∈ s, a' x k‖ < b)
    {ε δ : ℝ} (hεδ : ε < δ) (hs : ε + δ < 1)
    (he : ‖D.defect - T‖ ≤ ε) (he' : ∀ᶠ x in l, ‖(D' x).defect - T' x‖ ≤ ε) :
    ∀ᶠ x in l, Function.Exact (D' x).f (D' x).g ∧
      IsClosed (Set.range (D' x).f) ∧ IsClosed (Set.range (D' x).g) := by
  rw [D.defect_at_point hex hf hg, zero_sub, norm_neg] at he
  have ht := S.eventually_norm_le h h' hcoeff (he.trans_lt hεδ)
  refine (he'.and ht).mono fun x hx => (D' x).exact_closed ?_
  exact ((norm_le_norm_sub_add _ _).trans (add_le_add hx.1 hx.2)).trans_lt hs

end Shifts
end Weights

section Descent

variable {A₀ E₀ B₀ A₁ E₁ B₁ : Type*}
    [NormedAddCommGroup A₀] [NormedAddCommGroup E₀] [NormedAddCommGroup B₀]
    [NormedSpace 𝕜 A₀] [NormedSpace 𝕜 E₀] [NormedSpace 𝕜 B₀]
    [NormedAddCommGroup A₁] [NormedAddCommGroup E₁] [NormedAddCommGroup B₁]
    [NormedSpace 𝕜 A₁] [NormedSpace 𝕜 E₁] [NormedSpace 𝕜 B₁]

/-- Translate on the original rational open, restrict to a possibly much smaller
one, and evaluate at zero. The small open itself need not admit a translation.
Here `τ` already includes the restriction and `ev ∘ τ` is ordinary restriction. -/
theorem translate_then_evaluate
    (f₀ : A₀ →L[𝕜] E₀) (g₀ : E₀ →L[𝕜] B₀)
    (f : A →L[𝕜] E) (g : E →L[𝕜] B)
    (f₁ : A₁ →L[𝕜] E₁) (g₁ : E₁ →L[𝕜] B₁)
    (τA : A₀ →L[𝕜] A) (τE : E₀ →L[𝕜] E) (τB : B₀ →L[𝕜] B)
    (evA : A →L[𝕜] A₁) (evE : E →L[𝕜] E₁) (evB : B →L[𝕜] B₁)
    (hf : ∀ a, τE (f₀ a) = f (τA a)) (hg : ∀ z, τB (g₀ z) = g (τE z))
    (ef : ∀ a, evE (f a) = f₁ (evA a)) (eg : ∀ z, evB (g z) = g₁ (evE z))
    (h : Function.Exact f g ∧ IsClosed (Set.range f) ∧ IsClosed (Set.range g)) :
    (∀ z, g₀ z = 0 → evE (τE z) ∈ Set.range f₁) ∧
      (∀ z ∈ closure (Set.range f₀), evE (τE z) ∈ Set.range f₁) ∧
      (∀ b ∈ closure (Set.range g₀), evB (τB b) ∈ Set.range g₁) := by
  have fmem (z : E₀) (hz : τE z ∈ Set.range f) : evE (τE z) ∈ Set.range f₁ := by
    obtain ⟨a, ha⟩ := hz
    exact ⟨evA a, (ef a).symm.trans (congrArg evE ha)⟩
  refine ⟨fun z hz => fmem z ((h.1 _).mp ?_), ?_, ?_⟩
  · rw [← hg, hz, map_zero]
  · have hm : Set.MapsTo τE (Set.range f₀) (Set.range f) := by
      rintro _ ⟨a, rfl⟩
      exact ⟨_, (hf a).symm⟩
    have hc := hm.closure τE.continuous
    rw [h.2.1.closure_eq] at hc
    exact fun z hz => fmem z (hc hz)
  · have hm : Set.MapsTo τB (Set.range g₀) (Set.range g) := by
      rintro _ ⟨z, rfl⟩
      exact ⟨_, (hg z).symm⟩
    have hc := hm.closure τB.continuous
    rw [h.2.2.closure_eq] at hc
    intro b hb
    obtain ⟨z, hz⟩ := hc hb
    exact ⟨evE z, (eg z).symm.trans (congrArg evB hz)⟩

/-- Once a boundary can be tested locally, local primitives for cycles and
local membership of limits give exactness and closedness on global sections.
The boundary detection hypothesis is where acyclicity enters the argument. -/
theorem descend_primitives
    {X : Type*} {F : X → Type*} {U : X → Type*}
    (f : A →L[𝕜] E) (g : E →L[𝕜] B)
    (r : ∀ x, E → F x) (φ : ∀ x, U x → F x)
    (hfg : ∀ a, g (f a) = 0)
    (detect : ∀ z, (∀ x, r x z ∈ Set.range (φ x)) → z ∈ Set.range f)
    (solve : ∀ x z, g z = 0 → r x z ∈ Set.range (φ x))
    (lift : ∀ x, ∀ z ∈ closure (Set.range f), r x z ∈ Set.range (φ x)) :
    Function.Exact f g ∧ IsClosed (Set.range f) := by
  refine ⟨fun z => ⟨fun hz => detect z (fun x => solve x z hz), ?_⟩,
    isClosed_of_closure_subset fun z hz => detect z (fun x => lift x z hz)⟩
  rintro ⟨a, rfl⟩
  exact hfg a

end Descent

section Laurent

/-- Algebraic base change of the augmented Laurent sequence. Only the
intersection term is required to be flat over the Tate algebra. In particular
the ideal used for the quotient need not be radical. -/
theorem laurent_quotient_exact {T U V W : Type*} [CommRing T] [AddCommGroup U]
    [AddCommGroup V] [AddCommGroup W] [Module T U] [Module T V] [Module T W]
    [Module.Flat T W] (f : U →ₗ[T] V) (g : V →ₗ[T] W) (hf : Function.Injective f)
    (hex : Function.Exact f g) (hg : Function.Surjective g) (J : Ideal T) :
    Function.Injective (f.lTensor (T ⧸ J)) ∧
      Function.Exact (f.lTensor (T ⧸ J)) (g.lTensor (T ⧸ J)) ∧
      Function.Surjective (g.lTensor (T ⧸ J)) :=
  ⟨LinearMap.lTensor_injective_of_exact_of_flat g hg f hf hex _,
    lTensor_exact _ hex hg, LinearMap.lTensor_surjective _ hg⟩

end Laurent

section Rules

variable {I J K Γ Δ R : Type*} {w : I → ℝ} {u : J → ℝ} {v : K → ℝ}
    [NormedRing R]

/-- A family of partial shifts, possibly between different free modules.
A monomial outside the mask of a shift is sent to `none`. -/
structure Rule (I J Γ : Type*) (w : I → ℝ) (u : J → ℝ) where
  step : Γ → I → Option J
  ratio : Γ → ℝ
  weight_pos : ∀ i, 0 < w i
  ratio_pos : ∀ γ, 0 < ratio γ
  weight : ∀ γ i j, step γ i = some j → u j = ratio γ * w i

namespace Rule

variable (F : Rule I J Γ w u) (G : Rule J K Δ u v)

/-- Composition uses ordered pairs of shifts. The mask for the second
shift is evaluated on the output of the first. -/
def followedBy : Rule I K (Γ × Δ) w v where
  step gd i := (F.step gd.1 i).bind (G.step gd.2)
  ratio gd := G.ratio gd.2 * F.ratio gd.1
  weight_pos := F.weight_pos
  ratio_pos gd := mul_pos (G.ratio_pos _) (F.ratio_pos _)
  weight gd i k h := by
    cases he : F.step gd.1 i with
    | none => simp [he] at h
    | some j =>
      rw [he] at h
      rw [G.weight gd.2 j k h, F.weight _ _ _ he, mul_assoc]

/-- Addition concatenates the finite lists of shifts. -/
def plus (U : Rule I J Δ w u) : Rule I J (Γ ⊕ Δ) w u where
  step := Sum.elim F.step U.step
  ratio := Sum.elim F.ratio U.ratio
  weight_pos := F.weight_pos
  ratio_pos s := by
    cases s with
    | inl γ => exact F.ratio_pos γ
    | inr δ => exact U.ratio_pos δ
  weight s := by
    cases s with
    | inl γ => exact F.weight γ
    | inr δ => exact U.weight δ

/-- Apply one partial shift to a monomial. -/
def term (D : Coordinates E R J u) (j : Option J) (b : R) : E :=
  match j with
  | none => 0
  | some k => D.mono k b

variable [Fintype Γ] [Fintype Δ]

/-- Action of a finite linear combination of shifts on all individual monomials. -/
def Runs (C : Coordinates A R I w) (D : Coordinates E R J u)
    (a : Γ → R) (T : A →L[𝕜] E) : Prop :=
  ∀ i b, T (C.mono i b) = ∑ γ, term D (F.step γ i) (a γ * b)

variable {F G} {C : Coordinates A R I w} {D : Coordinates E R J u}
    {D' : Coordinates B R K v} {a : Γ → R} {b : Δ → R}
    {T : A →L[𝕜] E} {U : E →L[𝕜] B}

/-- Closure of finite shift operators under composition. -/
theorem Runs.comp (h : F.Runs C D a T) (h' : G.Runs D D' b U) :
    (F.followedBy G).Runs C D' (fun gd => b gd.2 * a gd.1) (U.comp T) := by
  intro i z
  rw [ContinuousLinearMap.comp_apply, h, map_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun γ _ => ?_
  cases he : F.step γ i with
  | none => simp [term, followedBy, he]
  | some j => simp [term, followedBy, he, h' j, mul_assoc]

/-- Closure of finite shift operators under addition. -/
theorem Runs.add {G' : Rule I J Δ w u} {U' : A →L[𝕜] E}
    (h : F.Runs C D a T) (h' : G'.Runs C D b U') :
    (F.plus G').Runs C D (Sum.elim a b) (T + U') := by
  intro i z
  rw [Fintype.sum_sum_type]
  change T (C.mono i z) + U' (C.mono i z) = _
  rw [h, h']
  rfl

variable [DecidableEq I]

/-- Collect contributions with the same input and output, including all
coefficient cancellations. -/
def collect (F : Rule I I Γ w w) : Shifts I Γ w where
  mask i j := Finset.univ.filter fun γ => F.step γ i = some j
  ratio := F.ratio
  weight_pos := F.weight_pos
  ratio_pos := F.ratio_pos
  weight i j γ h := F.weight γ i j (Finset.mem_filter.mp h).2

/-- A sum of partial shifts satisfies the entry formula used in
`Shifts.eventually_exact_closed`. The two extra conditions say that the
chosen coefficient maps are additive and have the expected values on monomials. -/
theorem Runs.represents {F : Rule I I Γ w w} {T : A →L[𝕜] A}
    (h : F.Runs C C a T)
    (map : I → A →+ R) (hmap : ∀ z j, C.coeff z j = map j z)
    (hmono : ∀ i j z, map j (C.mono i z) = if i = j then z else 0) :
    F.collect.Represents C a T := by
  intro i j z
  rw [hmap, h, map_sum]
  change _ = (∑ γ ∈ Finset.univ.filter (fun γ => F.step γ i = some j), a γ) * z
  rw [Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ _ => ?_
  cases he : F.step γ i with
  | none => simp [term]
  | some k => simp [term, hmono, ite_mul]

end Rule
end Rules

section Approximation

/-- The Neumann polynomial approximating a corrected inverse. The estimate
is uniform in the Banach space and holds also on the zero space. -/
theorem neumann_error [CompleteSpace E] (T : E →L[𝕜] E)
    {q : ℝ} (ht : ‖T‖ ≤ q) (hq : q < 1) {n : ℕ} (hn : 0 < n) :
    ‖Ring.inverse (1 - T) - ∑ i ∈ Finset.range n, T ^ i‖ * (1 - q) ≤ q ^ n := by
  let V := Ring.inverse (1 - T)
  have hV : (1 - T) * V = 1 :=
    Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one (ht.trans_lt hq))
  have hbound : ‖V‖ * (1 - q) ≤ 1 := by
    rw [mul_sub, mul_one, mul_comm ‖V‖ q, sub_le_iff_le_add]
    have h1 : ‖V - T * V‖ ≤ 1 := by
      rw [← one_sub_mul, hV]
      exact ContinuousLinearMap.norm_id_le
    exact (norm_le_norm_sub_add V (T * V)).trans
      (add_le_add h1 ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))))
  have he : (∑ i ∈ Finset.range n, T ^ i) = V - T ^ n * V := by
    rw [← one_sub_mul, ← geom_sum_mul_neg, mul_assoc, hV, mul_one]
  change ‖V - _‖ * _ ≤ _
  rw [he, sub_sub_cancel]
  calc
    _ ≤ (‖T ^ n‖ * ‖V‖) * (1 - q) :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (sub_nonneg.mpr hq.le)
    _ ≤ ‖T ^ n‖ * 1 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ ≤ q ^ n := by
      rw [mul_one]
      exact (norm_pow_le' _ hn).trans (pow_le_pow_left₀ (norm_nonneg _) ht _)

/-- A single truncation degree works for an arbitrary family of coefficient
rings as long as the leading-term error has a common strict bound. -/
theorem uniform_neumann {X : Type*} {E' : X → Type*}
    [∀ x, NormedAddCommGroup (E' x)] [∀ x, NormedSpace 𝕜 (E' x)]
    [∀ x, CompleteSpace (E' x)] (T : ∀ x, E' x →L[𝕜] E' x)
    {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) (ht : ∀ x, ‖T x‖ ≤ q)
    {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, ∀ x, ‖Ring.inverse (1 - T x) - ∑ i ∈ Finset.range n, T x ^ i‖ < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos he (sub_pos.mpr hq)) hq
  refine ⟨n + 1, fun x => ?_⟩
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hq.le)
  refine (neumann_error _ (ht x) hq (Nat.succ_pos n)).trans_lt (lt_of_le_of_lt ?_ hn)
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg hq₀ _) hq.le

end Approximation

section Leading

variable {I R : Type*} [NormedRing R] {w : I → ℝ}

/-- A dominant monomial has nonzero coefficient and strictly exceeds all others. -/
def Coordinates.Dominant (C : Coordinates E R I w) (i : I) (z : E) : Prop :=
  0 < ‖C.coeff z i‖ * w i ∧
    ∀ j, j ≠ i → ‖C.coeff z j‖ * w j < ‖C.coeff z i‖ * w i

/-- Approximation in the domain can preserve a specified leading position
in the image, even when the set of positions is infinite. -/
theorem Coordinates.dense_leader [IsUltrametricDist R]
    (C : Coordinates E R I w) (hw : ∀ i, 0 < w i)
    (hsub : ∀ x y i, C.coeff (x - y) i = C.coeff x i - C.coeff y i)
    (T : A →L[𝕜] E) (s : Set A) (hs : Dense s) {i : I} {a : A}
    (ha : C.Dominant i (T a)) : ∃ b ∈ s, C.Dominant i (T b) := by
  let c := ‖C.coeff (T a) i‖ * w i
  have ho : IsOpen {b : A | ‖T a - T b‖ < c} :=
    isOpen_lt (continuous_const.sub T.continuous).norm continuous_const
  obtain ⟨b, hb, e⟩ := hs.exists_mem_open ho ⟨a, by
    change ‖T a - T a‖ < c
    rw [sub_self, norm_zero]
    exact ha.1⟩
  have he (j : I) : ‖C.coeff (T a) j - C.coeff (T b) j‖ * w j < c := by
    rw [← hsub]
    exact (C.coeff_bound _ _).trans_lt e
  have eq : ‖C.coeff (T a) i‖ = ‖C.coeff (T b) i‖ := by
    have hh : ‖C.coeff (T a) i - C.coeff (T b) i‖ < ‖C.coeff (T a) i‖ :=
      lt_of_mul_lt_mul_right (he i) (hw i).le
    rw [sub_eq_add_neg] at hh
    exact (IsUltrametricDist.norm_eq_of_add_norm_lt_max (lt_max_of_lt_left hh)).trans
      (norm_neg _)
  refine ⟨b, hb, by rw [← eq]; exact ha.1, fun j hj => ?_⟩
  rw [← eq]
  have hv := IsUltrametricDist.norm_add_le_max
    (C.coeff (T b) j - C.coeff (T a) j) (C.coeff (T a) j)
  rw [sub_add_cancel, norm_sub_rev] at hv
  refine (mul_le_mul_of_nonneg_right hv (hw _).le).trans_lt ?_
  rw [max_mul_of_nonneg _ _ (hw _).le]
  exact max_lt (he j) (ha.2 j hj)

/-- For one free-module component there is a finite list of leading monomials
whose upward closure contains all leading positions. The witnesses can all be
chosen in a prescribed dense set of source vectors. -/
theorem Coordinates.finite_leaders [IsUltrametricDist R]
    (C : Coordinates E R I w) (hw : ∀ i, 0 < w i)
    (hsub : ∀ x y i, C.coeff (x - y) i = C.coeff x i - C.coeff y i)
    (T : A →L[𝕜] E) (s : Set A) (hs : Dense s)
    {ι : Type*} [Finite ι] (pos : (ι → ℕ) → I) :
    ∃ F : Finset (ι → ℕ),
      (∀ m ∈ F, ∃ b ∈ s, C.Dominant (pos m) (T b)) ∧
      (∀ n a, C.Dominant (pos n) (T a) → ∃ m ∈ F, m ≤ n) := by
  let U : Set (ι → ℕ) := {m | ∃ a, C.Dominant (pos m) (T a)}
  let D := {m | Minimal (fun x => x ∈ U) m}
  have hd : D.Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro i hi j hj hn hij
    exact hn (le_antisymm hij (hj.2 hi.1 hij))
  refine ⟨hd.toFinset, ?_, ?_⟩
  · intro m hm
    obtain ⟨a, ha⟩ := (hd.mem_toFinset.mp hm).1
    exact C.dense_leader hw hsub T s hs ha
  · intro n a ha
    obtain ⟨m, hm, hm'⟩ :=
      (Set.isPWO_of_wellQuasiOrderedLE U).exists_le_minimal (a := n) ⟨a, ha⟩
    exact ⟨m, hd.mem_toFinset.mpr hm', hm⟩

end Leading
end LocalPerfectoid.ScottishBook.Translation
