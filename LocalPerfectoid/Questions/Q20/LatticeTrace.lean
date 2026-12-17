module
public import LocalPerfectoid.Questions.Q20.ReducedTrace
public import LocalPerfectoid.Questions.Q20.Divider
import Mathlib.Tactic.Ring

/-! # The scaled Kummer lattice is almost integrally closed -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Kummer.Data
open Finset Algebra

variable {p : ℕ} [hp : Fact p.Prime] {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {S : Subring A} [IsIntegrallyClosedIn S A] (D : Data p S)
    (u : Sˣ) (b : PowerBasis A B) (hd : b.dim = p)
    (hu : b.gen ^ p = algebraMap A B (u.val : A)) (hB : IsUnit (p : B))
local notation "ι" => algebraMap A B
local notation "φ" => RingHom.comp (algebraMap A B) (Subring.subtype S)
local notation "L" => lattice D φ u (PowerBasis.gen b)
local notation "j" => baseMap D φ u (PowerBasis.gen b)

include hu hB in
lemma bounded_trace {y : B} (hy : (φ).IsIntegralElem y) (z : L) :
    ι (trace A B (z.val * (b.gen * y))) ∈ L := by
  have hi (v : B) (hv : v ∈ L) : (φ).IsIntegralElem v :=
    (D.integral hp.out φ u b.gen hB hu ⟨v, hv⟩).map (L).subtype
  have h := trace_integral b.basis S.subtype
    ((hi z.val z.property).mul φ ((hi _ (D.mem_root hp.out φ u b.gen hB)).mul φ hy))
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral
    (show IsIntegral S (trace A B (z.val * (b.gen * y))) from h)
  rw [← ha]
  exact (j a).property

include hd hu hB in
lemma divider_mem {y : B} (hy : (φ).IsIntegralElem y) (m : ℕ) (hm : 0 < m) :
    ∃ z ∈ L, (p : B) * ι (u.val : A) * y = φ (scale D.t m ^ (p - 1)) * z := by
  let := (j).toAlgebra
  let T : (L) →ₗ[S] (L) := {
    toFun z := ⟨_, D.bounded_trace u b hu hB hy z⟩
    map_add' z w := Subtype.ext (by
      change ι (trace A B ((z.val + w.val) * (b.gen * y))) = _ + _
      rw [add_mul, map_add, map_add])
    map_smul' a z := Subtype.ext (by
      change ι (trace A B ((ι a.val * z.val) * (b.gen * y))) =
        ι a.val * ι (trace A B (z.val * (b.gen * y)))
      rw [mul_assoc, ← Algebra.smul_def, map_smul, smul_eq_mul, map_mul]) }
  let X : L := ⟨b.gen, D.mem_root hp.out φ u b.gen hB⟩
  obtain ⟨a, z, hz, he⟩ := D.coordinate_exists hp.out φ u b.gen hB m hm
  have hc : scale D.t m ^ (p - 1) ∣ (p : S) := by
    rw [D.relation hp.out m]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨v, hv⟩ := divider_linear hp.out X ⟨z, hz⟩ a (scale D.t m) (Subtype.ext he) hc T
  have ht := congrArg (L).subtype hv
  rw [map_sum, map_mul] at ht
  refine ⟨v.val, v.property, ?_⟩
  rw [← divider_trace b hd hu]
  refine Eq.trans ?_ ht
  exact sum_congr rfl fun _ _ ↦ rfl

include hd hu hB in
/-- Every element integral over S is carried into the explicit
Kummer lattice by each positive level of the chosen root system. -/
lemma scaled_mem {y : B} (hy : (φ).IsIntegralElem y) (m : ℕ) (hm : 0 < m) :
    φ (D.t m) * y ∈ L := by
  let v := D.e * u
  obtain ⟨z, hz, he⟩ := D.divider_mem u b hd hu hB
    (hy.mul φ ((φ).isIntegralElem_map (x := (v⁻¹).val))) m hm
  have hc := (D.unit_scale hp.out φ hB m).pow (p - 1)
  have hm : (p : B) = φ D.e.val * (φ (scale D.t m) ^ (p - 1) * φ (D.t m)) := by
    rw [← map_natCast φ, D.relation hp.out m, map_mul, map_mul, map_pow]
  have hv : φ D.e.val * ι (u.val : A) * φ (v⁻¹).val = 1 := by
    change φ D.e.val * φ u.val * φ (v⁻¹).val = _
    rw [← map_mul, ← map_mul, show D.e.val * u.val = v.val from rfl, v.mul_inv, map_one]
  have e : φ (D.t m) * y = z := by
    apply hc.mul_right_inj.mp
    rw [map_pow] at he
    rw [← he, hm]
    calc
      _ = φ (scale D.t m) ^ (p - 1) * (φ (D.t m) * y) * 1 := (mul_one _).symm
      _ = _ := by rw [← hv]; ring
  exact e.symm ▸ hz

end ScottishTwenty.Kummer.Data
end
