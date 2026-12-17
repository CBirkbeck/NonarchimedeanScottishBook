module
public import LocalPerfectoid.Questions.Q20.Envelope
import Mathlib.Tactic.Ring

/-! # Cyclic actions on the fibrewise enlargement -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Envelope
open Polynomial SwanAscent Descent Finset Function

variable {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {B : Subalgebra A R} (g : R →ₐ[A] R)
  (h : ∀ x ∈ B, g x ∈ B)
local notation "j" => algebraMap A R

lemma stable_radical (q : Ideal A) {x : R} (hx : x ∈ (q.map j).radical) :
    g x ∈ (q.map j).radical := by
  have he : g.toRingHom.comp j = j := RingHom.ext g.commutes
  have hh : Ideal.map g.toRingHom (q.map j) = q.map j := by rw [Ideal.map_map, he]
  obtain ⟨m, hm⟩ := hx
  have hmem := Ideal.mem_map_of_mem g.toRingHom hm
  rw [hh] at hmem
  exact ⟨m, by rw [← map_pow]; exact hmem⟩

include h in
lemma stable {x : R} (hx : x ∈ ring B) : g x ∈ ring B := by
  intro q hq
  obtain ⟨s, hs, b, hb⟩ := hx q hq
  refine ⟨s, hs, ⟨g b, h b b.property⟩, ?_⟩
  have hh := stable_radical g q hb
  rw [map_sub, map_mul, g.commutes] at hh
  exact hh

variable {n : ℕ} (hg : ∀ z, g^[n] z = z)

include hg in
lemma cyclic_sum (z : R) :
    g (∑ i ∈ range n, g^[i] z) = ∑ i ∈ range n, g^[i] z := by
  rw [map_sum]
  have H := sum_range_succ' (fun i ↦ g^[i] z) n
  rw [sum_range_succ, hg] at H
  simp only [iterate_succ_apply', iterate_zero_apply] at H
  exact add_right_cancel H.symm

include h hg in
theorem fixed [Algebra.IsIntegral A R] [IsReduced R]
    (hi : Injective j) (hs : SwanSeminormal A) (hu : IsUnit (n : A))
    (hf : ∀ b ∈ B, g b = b → ∃ a : A, b = j a)
    {x : R} (hx : x ∈ ring B) (he : g x = x) : ∃ a : A, x = j a := by
  suffices ∃ a, j a = x from this.imp fun _ e ↦ e.symm
  apply integral_descent hi hs
  intro q hq
  obtain ⟨s, hs', b, hb⟩ := hx q hq
  have hc (i : ℕ) : g^[i] b.val ∈ B := by
    induction i with
    | zero => exact b.property
    | succ i ih => rw [iterate_succ_apply']; exact h _ ih
  obtain ⟨a, ha⟩ := hf _ (B.sum_mem (fun i (_ : i ∈ range n) ↦ hc i)) (cyclic_sum g hg _)
  have hn : (n : A) ∉ q := fun hn ↦ hq.ne_top (Ideal.eq_top_of_isUnit_mem q hn hu)
  refine ⟨(n : A) * s, a, fun h ↦ (hq.mem_or_mem h).elim hn hs', ?_⟩
  let I := (q.map j).radical
  have H (i : ℕ) : j s * x - g^[i] b.val ∈ I := by
    induction i with
    | zero => exact hb
    | succ i ih =>
      have t := stable_radical g q ih
      rw [map_sub, map_mul, g.commutes, he] at t
      rw [iterate_succ_apply']; exact t
  have ht := I.sum_mem (fun i (_ : i ∈ range n) ↦ H i)
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ha, ← mul_assoc] at ht
  rw [map_mul, map_natCast]
  exact ht

end ScottishTwenty.Envelope
end
