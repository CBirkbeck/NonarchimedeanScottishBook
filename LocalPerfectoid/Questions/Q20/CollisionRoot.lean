module

public import LocalPerfectoid.Questions.Q20.AlgebraicCuts
public import Mathlib.RingTheory.Ideal.GoingUp

/-! # Frobenius on a finite algebra of compatible tuples modulo the radical of p -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Collision Descent

variable {P Λ : Type} [CommRing P] [Fintype Λ]

theorem radical_nat_of_coordinates (S : Subalgebra P (Λ → P))
    (x : S) (n : ℕ) (hx : ∀ i, x.val i ∈ (Ideal.span {(n : P)}).radical) :
    x ∈ (Ideal.span {(n : S)}).radical := by
  choose e he using (show ∀ i, ∃ d : ℕ, x.val i ^ d ∈ Ideal.span {(n : P)} from hx)
  let N := Finset.univ.sup e
  have hp (i) : (n : P) ∣ x.val i ^ N :=
    (Ideal.mem_span_singleton.mp (he i)).trans
      (pow_dvd_pow _ (Finset.le_sup (f := e) (Finset.mem_univ i)))
  choose z hz using hp
  have heq : x.val ^ N = (n : Λ → P) * z := by
    funext i
    rw [Pi.pow_apply, Pi.mul_apply, Pi.natCast_apply]
    exact hz i
  have : Algebra.IsIntegral S (Λ → P) := Algebra.IsIntegral.tower_top P
  rw [Ideal.radical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  rintro Q ⟨hQ, hQ'⟩
  obtain ⟨J, _, hJ, hJ'⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q (⊥ : Ideal (Λ → P))
    (by
      intro a ha
      have ha' : (a : S).val = 0 := ha
      rw [show a = 0 from Subtype.ext ha']
      exact Q.zero_mem)
  have hn : (n : S) ∈ Q := hQ (Ideal.mem_span_singleton_self _)
  rw [← hJ'] at hn ⊢
  change (n : Λ → P) ∈ J at hn
  exact hJ.mem_of_pow_mem N (show x.val ^ N ∈ J by rw [heq]; exact J.mul_mem_right z hn)

variable (p : ℕ) [hp : Fact p.Prime]
    (hroot : ∀ b : P, ∃ y : P, (p : P) ∣ b - y ^ p)
    (hS : ∀ J : Ideal P, J.IsRadical → SwanSeminormal (P ⧸ J))

omit hp in
include hroot hS in
private theorem lift_cut_root {J : Ideal P} (hJ : J.IsRadical) (b : P) (hb : b ∈ J) :
    ∃ y ∈ J, b - y ^ p ∈ (Ideal.span {(p : P)}).radical := by
  let I := Ideal.span {(p : P)}
  obtain ⟨x, hx⟩ := hroot b
  have hxb : b - x ^ p ∈ I := Ideal.mem_span_singleton.mpr hx
  have hk : x ∈ J ⊔ I.radical := by
    apply radical_sum hS hJ (Ideal.radical_isRadical I)
    refine ⟨p, ?_⟩
    have h1 : b ∈ J ⊔ I.radical := Ideal.mem_sup_left hb
    have h2 : b - x ^ p ∈ J ⊔ I.radical := Ideal.mem_sup_right (Ideal.le_radical hxb)
    simpa using Ideal.sub_mem _ h1 h2
  obtain ⟨y, hy, a, ha, rfl⟩ := Submodule.mem_sup.mp hk
  refine ⟨y, hy, ?_⟩
  have hx' : b - (y + a) ^ p ∈ I.radical := Ideal.le_radical hxb
  have hh : (y + a) ^ p - y ^ p ∈ I.radical :=
    I.radical.mem_of_dvd (sub_dvd_pow_sub_pow _ _ p) (by simpa using ha)
  simpa using I.radical.add_mem hx' hh

include hroot hS in
theorem collision_root (t : Λ → P) (x : collision t) :
    ∃ y : collision t, x - y ^ p ∈ (Ideal.span {(p : collision t)}).radical := by
  let I := (Ideal.span {(p : P)}).radical
  let φ := Ideal.Quotient.mk I
  let Q (z : Λ → P) := ∃ y : Λ → P, y ∈ collision t ∧ ∀ i, φ (z i) = φ (y i) ^ p
  have h0 : Q 0 := ⟨0, (collision t).zero_mem, by simp [hp.out.ne_zero]⟩
  have hadd (z w : Λ → P) (hz : Q z) (hw : Q w) : Q (z + w) := by
    obtain ⟨u, hu, he⟩ := hz
    obtain ⟨v, hv, hf⟩ := hw
    refine ⟨u + v, (collision t).add_mem hu hv, fun i ↦ ?_⟩
    rcases subsingleton_or_nontrivial (P ⧸ I) with h | h
    · exact Subsingleton.elim _ _
    have h₀ : (p : P ⧸ I) = 0 := by
      rw [← map_natCast φ]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical (Ideal.mem_span_singleton_self _))
    have : CharP (P ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr h₀
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add, add_pow_char, he, hf]
  have hcut (u : Finset Λ) (b : P) (hb : b ∈ crossing (rootIdeal t) u) : Q (piece u b) := by
    obtain ⟨y, hy, he⟩ := lift_cut_root p hroot hS (crossing_rad (rootIdeal_rad t) u) b hb
    refine ⟨piece u y, cut_mem t u hy, fun i ↦ ?_⟩
    have hf : φ b = φ (y ^ p) := Ideal.Quotient.eq.mpr he
    by_cases hi : i ∈ u
    · simpa [piece, hi] using hf
    · simp [piece, hi, hp.out.ne_zero]
  obtain ⟨y, hy, he⟩ := algebraic_cuts hS (rootIdeal t) (rootIdeal_rad t)
    (rootIdeal_symm t) (rootIdeal_triangle t hS) x.val x.property Q h0 hadd hcut
  refine ⟨⟨y, hy⟩, radical_nat_of_coordinates _ _ _ (fun i ↦ ?_)⟩
  change x.val i - y i ^ p ∈ I
  apply Ideal.Quotient.eq.mp
  rw [map_pow]
  exact he i

end ScottishTwenty.Ordinary
end
