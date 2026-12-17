module
public import LocalPerfectoid.Questions.Q20.BoundedLift
import Mathlib.Tactic.Ring

/-! # A bounded correction for tuples evaluated over a reduced ring -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Descent
open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {P R ι : Type} [CommRing P] [CommRing R] [IsReduced R]
    [UniformSpace P] [IsUniformAddGroup P] [IsTopologicalRing P] [IsTateRing P]
    [CompleteSpace P] [T2Space P] [IsPerfectoidTateRing p P]
local notation "S" => powerBoundedSubring P

lemma component (a : R) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsReduced T) (q : R →+* T),
      ∀ b c, q b = q c ↔ a * b = a * c := by
  let I : Ideal R := {
    carrier := {b | a * b = 0}
    add_mem' := fun {b c} hb hc ↦ show a * (b + c) = 0 by rw [mul_add, hb, hc, add_zero]
    zero_mem' := mul_zero a
    smul_mem' := fun r b hb ↦ show a * (r * b) = 0 by rw [mul_left_comm, hb, mul_zero] }
  have : IsReduced (R ⧸ I) := by
    rw [isReduced_iff_pow_one_lt 2 (by decide)]
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change a * x ^ 2 = 0 at hx
    exact IsReduced.eq_zero (a * x) ⟨2, by rw [mul_pow, sq a, mul_assoc, hx, mul_zero]⟩
  refine ⟨R ⧸ I, inferInstance, inferInstance, Ideal.Quotient.mk I, fun b c ↦ ?_⟩
  rw [Ideal.Quotient.eq]
  change a * (b - c) = 0 ↔ _
  rw [mul_sub, sub_eq_zero]

include p in
theorem lift_family [Fintype ι] (f : (ι → P) →+* R) (x : ι → P)
    (hx : (f.comp ((algebraMap P (ι → P)).comp (S).subtype)).IsIntegralElem (f x))
    {v : P} (hv : IsPseudoUniformizer v) (hv' : v ∈ S) :
    ∃ y : ι → P, (∀ i, y i ∈ S) ∧ f y = f (fun i ↦ v * x i) := by
  classical
  let E (i : ι) : ι → P := Pi.single i 1
  let g := f.comp (algebraMap P (ι → P))
  have he (i : ι) (y : ι → P) : f (E i) * f y = f (E i) * g (y i) := by
    rw [RingHom.comp_apply, ← map_mul, ← map_mul]
    congr 1
    funext j
    by_cases h : j = i
    · subst j; rfl
    · simp [E, h]
  have aux (i : ι) : ∃ b ∈ S, f (E i) * g b = f (E i) * g (v * x i) := by
    obtain ⟨T, _, _, q, hq⟩ := component (f (E i))
    have h : ((q.comp g).comp (S).subtype).IsIntegralElem ((q.comp g) (x i)) := by
      change ((q.comp g).comp (S).subtype).IsIntegralElem (q (g (x i)))
      rw [← (hq _ _).mpr (he i x)]
      exact hx.map q
    obtain ⟨b, hb, hb'⟩ := lift_integral (p := p) (q.comp g) h hv hv'
    exact ⟨b, hb, (hq _ _).mp hb'⟩
  choose y hy hy' using aux
  refine ⟨y, hy, ?_⟩
  have hE : ∑ i, f (E i) = 1 := by
    rw [← map_sum, ← map_one f]
    congr 1
    funext i
    simp [E, Finset.sum_apply, Pi.single_apply]
  rw [← one_mul (f y), ← one_mul (f (fun i ↦ v * x i)), ← hE, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ (he i y).trans
    ((hy' i).trans (he i (fun j ↦ v * x j)).symm)

end ScottishTwenty.Descent
end
