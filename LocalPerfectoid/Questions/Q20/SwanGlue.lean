module
public import LocalPerfectoid.Questions.Q20.LaurentCut
import Mathlib.Tactic.Ring

/-! # Gluing the square-cube ratio across a Laurent cut -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Laurent
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter ScottishNine.Laurent
variable {A B C E : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsTateRing C]
    [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [IsTateRing E]
    {l : A →+* B} {r : A →+* C} {s : B →+* E} {t : C →+* E}
    (H : StrictCut l r s t)

omit [IsTopologicalRing A] [IsTateRing A] [IsTopologicalRing B] [IsTateRing B] [IsTopologicalRing C]
  [IsTateRing C] [IsTopologicalRing E] [IsTateRing E] in
include H in
theorem reflect (x : A) (hb : IsPowerBounded (l x)) (hc : IsPowerBounded (r x)) :
    IsPowerBounded x := by
  have he : IsPowerBounded ((l.prod r) x) := isPowerBounded_prod_iff.mpr ⟨hb, hc⟩
  rw [isPowerBounded_iff, TauCeti.Huber.isBounded_iff]
  intro U hU
  rw [H.diagonal.isInducing.nhds_eq_comap, map_zero] at hU
  obtain ⟨W, hW, hw⟩ := mem_comap.mp hU
  obtain ⟨V, hV, hv⟩ := TauCeti.Huber.isBounded_iff.mp (isPowerBounded_iff.mp he) W hW
  refine ⟨(l.prod r) ⁻¹' V, H.diagonal.continuous.continuousAt.preimage_mem_nhds
    (by rw [map_zero]; exact hV), ?_⟩
  rintro _ ⟨x, hx, _, ⟨n, rfl⟩, rfl⟩
  apply hw
  rw [Set.mem_preimage, map_mul, map_pow]
  exact hv (Set.mul_mem_mul hx (Set.mem_range_self n))

omit [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A] in
lemma ratio {x y : A} (he : x ^ 3 = y ^ 2) (hu : IsUnit x) : ∃ z, z ^ 2 = x ∧ z ^ 3 = y := by
  obtain ⟨z, hz⟩ := hu.dvd (a := y)
  have hs : z ^ 2 = x := (hu.pow 2).mul_left_cancel (by
    rw [← mul_pow, ← hz, ← he]; ring)
  exact ⟨z, hs, by rw [pow_succ, hs, ← hz]⟩

lemma power_error {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R]
    {x y c : R} (hx : IsPowerBounded x) (hy : IsPowerBounded y)
    (hd : IsPowerBounded ((x - y) * c)) (n : ℕ) : IsPowerBounded ((x ^ n - y ^ n) * c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (x ^ (n + 1) - y ^ (n + 1)) * c = x ^ n * ((x - y) * c) + y * ((x ^ n - y ^ n) * c) by
    ring]
    exact ((hx.pow _).mul hd).add (hy.mul ih)

omit [IsTateRing E] in
include H in
theorem glue (a b : A) (ha : IsPowerBounded a) (he : a ^ 3 = b ^ 2)
    (d e : Aˣ) (hd : IsPowerBounded (d : A)) (he' : IsPowerBounded (e : A))
    (hl : IsPowerBounded (l (a * (↑(d * e)⁻¹ : A) ^ 2))) (hr : IsUnit (r a))
    (lift : ∀ z : E, IsPowerBounded z → s (l (e : A)) * z ∈ image s t) :
    ∃ z : A, IsPowerBounded z ∧ IsPowerBounded ((z ^ 2 - a) * (↑d⁻¹ : A)) ∧
      IsPowerBounded ((z ^ 3 - b) * (↑d⁻¹ : A)) := by
  obtain ⟨y, hy, hy'⟩ := ratio (x := r a) (y := r b) (by rw [← map_pow, ← map_pow, he]) hr
  have hby := IsPowerBounded.of_pow (x := y) (by decide : 2 ≠ 0)
    (by rw [hy]; exact ha.map_of_isTateRing H.cr.continuousAt)
  let w := (↑(d * e)⁻¹ : A)
  have hbw : IsPowerBounded (t y * t (r w)) := by
    apply IsPowerBounded.of_pow (by decide : 2 ≠ 0)
    rw [← map_mul, ← map_pow, mul_pow, hy, ← map_pow, ← map_mul, ← H.comm]
    exact hl.map_of_isTateRing H.cp.continuousAt
  obtain ⟨i, j, hi, hj, hij⟩ := (image_mem s t).mp (lift _ hbw)
  have hx : s (l (d : A) * i) = t (y + r (d : A) * j) := by
    have h : s (l (d : A)) * (s (l (e : A)) * (t y * t (r w))) = t y := by
      rw [H.comm, H.comm, ← map_mul, ← map_mul, ← map_mul]
      congr 1
      rw [mul_left_comm (r (e : A)), mul_left_comm (r (d : A)), ← mul_assoc (r _), ← map_mul,
        ← map_mul, ← Units.val_mul, show ↑(d * e) * w = (1 : A) from Units.mul_inv _, map_one,
        mul_one]
    rw [map_mul, map_add, map_mul, ← h, ← hij, H.comm]
    ring
  obtain ⟨z, hz, hz'⟩ := H.glue _ _ hx
  have hlz : IsPowerBounded (l (z * ↑d⁻¹)) := by
    rw [map_mul, hz, mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul]; exact hi
  have hrz : IsPowerBounded ((r z - y) * r (↑d⁻¹ : A)) := by
    rw [hz', add_sub_cancel_left, mul_right_comm, ← map_mul, Units.mul_inv, map_one,
      one_mul]; exact hj
  have hz0 : IsPowerBounded z := reflect H _
    (by rw [hz]; exact (hd.map_of_isTateRing H.cl.continuousAt).mul hi)
    (by rw [hz']; exact hby.add ((hd.map_of_isTateRing H.cr.continuousAt).mul hj))
  have hza : IsPowerBounded (l (a * ↑d⁻¹)) := by
    have hh := hl.mul ((hd.mul (he'.pow 2)).map_of_isTateRing H.cl.continuousAt)
    rw [← map_mul, show a * (↑(d * e)⁻¹ : A) ^ 2 * ((d : A) * (e : A) ^ 2) = a * ↑d⁻¹ by
      rw [mul_inv_rev, Units.val_mul, mul_pow]
      calc
        _ = a * ↑d⁻¹ * ((d : A) * ↑d⁻¹) * ((e : A) * ↑e⁻¹) ^ 2 := by ring
        _ = _ := by rw [Units.mul_inv, Units.mul_inv]; simp] at hh
    exact hh
  have hzb : IsPowerBounded (l (b * ↑d⁻¹)) := by
    apply IsPowerBounded.of_pow (by decide : 2 ≠ 0)
    rw [← map_pow, mul_pow, ← he, show a ^ 3 * (↑d⁻¹ : A) ^ 2 = a * (a * ↑d⁻¹) ^ 2 by
      ring, map_mul, map_pow]
    exact (ha.map_of_isTateRing H.cl.continuousAt).mul (hza.pow _)
  have aux (n : ℕ) (hn : 0 < n) (c : A) (hc : y ^ n = r c) (hcl : IsPowerBounded (l (c * ↑d⁻¹))) :
      IsPowerBounded ((z ^ n - c) * (↑d⁻¹ : A)) := by
    apply reflect H
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [sub_mul, pow_succ, mul_assoc, map_sub, map_mul, sub_eq_add_neg]
      exact (((hz0.pow _).map_of_isTateRing H.cl.continuousAt).mul hlz).add hcl.neg
    · rw [map_mul, map_sub, map_pow, ← hc]
      exact power_error (hz0.map_of_isTateRing H.cr.continuousAt) hby hrz n
  exact ⟨z, hz0, aux 2 (by decide) _ hy hza, aux 3 (by decide) _ hy' hzb⟩

end ScottishTwenty.Laurent
end
