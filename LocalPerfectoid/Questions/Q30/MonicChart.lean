module

public import LocalPerfectoid.Questions.Q30.Monic
public import LocalPerfectoid.Questions.Q30.RangeChart
import LocalPerfectoid.Questions.Q30.OrdinaryDimension

/-!
# Scalar cancellation in the actual uniform chart modulo a monic polynomial

Ordinary disc division need not give horizontal remainders. For
`a * f = P * g`, however, the ambient quotient `q` of `f` by `P`
satisfies `g = a * q`. The chart equations descend from `g` to `q`
by cancellation at every radius.
-/

public section
namespace ScottishThirty.Deformation.Range

open Annulus Radii Disc

private theorem low_cancel {A : Type} [CommRing A] [IsDomain A]
    {d : ℕ → A →+ A} {a : A} (ha : a ≠ 0)
    (hd : ∀ i x, d i (a * x) = a * d i x)
    {n : ℕ} {x : A} (h : Low d n (a * x)) : Low d n x := by
  induction n generalizing x with
  | zero => exact (mul_eq_zero.mp (show a * x = 0 from h)).resolve_left ha
  | succ n ih =>
    rw [Low] at h ⊢
    intro i
    exact ih (by simpa only [hd] using h i)

variable {F : Type} [Field F] {l r t : ℝ}

private theorem test_cancel {a : Fibre F t} (ha : a ≠ 0)
    (h₀ : ∀ i, rootOp t i a = 0)
    (h₁ : ∀ i (hi : t ≤ s i), term (1, 0) 1 * δ i hi a = 0)
    {x : ℕ → Fibre F t} (h : Test t (fun n ↦ a * x n)) : Test t x := by
  let : IsDomain (Fibre F t) := ordinary_domain _ le_rfl
  have hr (i : ℕ) (y : Fibre F t) : rootOp t i (a * y) = a * rootOp t i y := by
    rw [rootOp_rule, h₀, mul_zero, add_zero]
  refine ⟨fun n ↦ low_cancel ha hr (h.1 n), ?_⟩
  intro i hi
  obtain ⟨hzero, hrec⟩ := h.2 i hi
  rw [hr] at hzero
  refine ⟨(mul_eq_zero.mp hzero).resolve_left ha, ?_⟩
  intro n
  have e := hrec n
  rw [hr, δ_rule, mul_add, mul_left_comm _ (x n), h₁, mul_zero, add_zero,
    mul_left_comm _ a] at e
  exact mul_left_cancel₀ ha e

/-- The chart is saturated in the ambient algebra for multiplication by
each nonzero element of the chart independent of the disc variable. -/
theorem cancel_constant {a : SectionRing F l r} (ha : a ≠ 0)
    (hc : C a ∈ chart F l r) {x : Raw F l r} (h : C a * x ∈ chart F l r) :
    x ∈ chart F l r := by
  intro t hl hr
  have hn := (map_ne_zero_iff _ (ev_inj hl hr)).mpr ha
  have h₀ (i : ℕ) : rootOp t i (ev hl hr a) = 0 := by
    have hv := (hc t hl hr).1 0
    rw [Low] at hv
    simpa only [Low, atRadius, entry_C, ite_true] using hv i
  have h₁ (i : ℕ) (hi : t ≤ s i) : term (1, 0) 1 * δ i hi (ev hl hr a) = 0 := by
    simpa [atRadius] using ((hc t hl hr).2 i hi).2 0 |>.symm
  apply test_cancel hn h₀ h₁
  have e : atRadius hl hr (C a * x) = fun n ↦ ev hl hr a * atRadius hl hr x n := by
    funext n
    rw [atRadius, entry_C_mul, map_mul]
    rfl
  rw [← e]
  exact h t hl hr

variable {P : Polynomial (SectionRing F l r)} {a : SectionRing F l r}

/-- Divisibility by the chart polynomial descends after cancellation of
a nonzero scalar. This also applies when the polynomial is divisible by X. -/
theorem monic_dvd_of_scalar_mul (hlr : l ≤ r) (hP : IntegralMonic P)
    (ha : a ≠ 0) (c g f : Piece F l r) (hc : c.val = C a) (hg : g.val = poly P)
    (hd : g ∣ c * f) : g ∣ f := by
  let : IsDomain (SectionRing F l r) := ordinary_domain _ hlr
  let : IsDomain (Raw F l r) := Disc.domain
  obtain ⟨b, hb⟩ := hd
  have e : C a * f.val = poly P * b.val := by
    rw [← hc, ← hg]
    exact congrArg Subtype.val hb
  have hz := (hP.rem_eq_zero_iff_dvd _).mpr (show poly P ∣ C a * f.val from ⟨_, e⟩)
  rw [hP.rem_C_mul] at hz
  obtain ⟨q, hq⟩ := (hP.rem_eq_zero_iff_dvd f.val).mp
    ((mul_eq_zero.mp hz).resolve_left (Polynomial.C_ne_zero.mpr ha))
  have hn : poly P ≠ 0 := norm_ne_zero_iff.mp (hP.norm_poly.trans_ne one_ne_zero)
  have he : C a * q = b.val := by
    rw [hq, mul_left_comm] at e
    exact mul_left_cancel₀ hn e
  have hq' : q ∈ chart F l r :=
    cancel_constant ha (hc ▸ c.property) (he.symm ▸ b.property)
  refine ⟨⟨q, hq'⟩, Subtype.ext ?_⟩
  change f.val = g.val * q
  rwa [hg]

/-- Scalar torsion-freeness of the monic quotient of the uniform chart. -/
theorem monic_quotient_injective (hlr : l ≤ r) (hP : IntegralMonic P)
    (ha : a ≠ 0) (c g : Piece F l r) (hc : c.val = C a) (hg : g.val = poly P) :
    Function.Injective (fun x : Piece F l r ⧸ Ideal.span {g} ↦
      Ideal.Quotient.mk (Ideal.span {g}) c * x) := by
  intro x y h
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective y
  change Ideal.Quotient.mk _ c * Ideal.Quotient.mk _ u =
    Ideal.Quotient.mk _ c * Ideal.Quotient.mk _ v at h
  rw [← sub_eq_zero, ← mul_sub, ← map_sub, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at h
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact monic_dvd_of_scalar_mul hlr hP ha c g _ hc hg h

end ScottishThirty.Deformation.Range
