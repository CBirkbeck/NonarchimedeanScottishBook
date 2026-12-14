module

public import LocalPerfectoid.Shared.Extended

/-!
# Frobenius on the finite comparison rings
-/

@[expose] public section
namespace LocalPerfectoid.Sparse

variable {p : ℕ} [Fact p.Prime] {x y : ℚ}

theorem InGrid.divide (h : InGrid p x) : InGrid p (x / p) := by
  obtain ⟨k, a, ha⟩ := h
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨k+1, a, by rw [pow_succ, Nat.cast_mul, mul_comm ((p^k : ℕ) : ℚ) (p : ℚ), ← mul_assoc,
    div_mul_cancel₀ _ hp, ha]⟩

theorem Degree.divide (h : Degree p x) : Degree p (x / p) := by
  obtain ⟨k, a, ha⟩ := h
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨k+1, a, by rw [pow_succ, Nat.cast_mul, mul_comm ((p^k : ℕ) : ℚ) (p : ℚ), ← mul_assoc,
    div_mul_cancel₀ _ hp, ha]⟩

theorem Mem.divide_zero (h : Mem p x y 0) : Mem p (x / p) (y / p) 0 := by
  have hp : 0 ≤ (p : ℚ) := Nat.cast_nonneg _
  obtain ⟨hx,hy,h1,h2⟩ := (Mem.zero_iff (Fact.out : p.Prime).two_le).mp h
  exact Mem.cone hx.divide hy.divide (by rw [← neg_div]; exact div_le_div_of_nonneg_right h1 hp)
    (div_le_div_of_nonneg_right h2 hp)

variable {F : Type*} [NontriviallyNormedField F]

theorem Powers.divide_pow (P : Powers F p) (hx : InGrid p x) :
    P.val (x / p) ^ p = P.val x := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← (P.pow hx.divide p).2, mul_div_cancel₀ _ hp]

namespace Coords

variable {A : Coords F p} (M : A.Model) (outer : Bool)

include M in
theorem root_term (t : Term F) (ht : A.good outer t) :
    ∃ y ∈ A.extended outer, y ^ p = A.value t := by
  obtain ⟨hc,hm,hn,hi,hj,hd⟩ := ht.1
  obtain ⟨b,hb,hc'⟩ := M.roots _ hc
  let u : Term F := ⟨b,t.m/p,t.n/p,t.i/p,t.j/p,t.d/p⟩
  have hu : A.good outer u := by
    refine ⟨⟨hb,hm.divide,hn.divide,hi.divide,hj.divide,hd.divide⟩, ?_, ?_⟩
    · exact ht.2.1.imp_left (fun h => by simp [u,h])
    · intro h
      have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      have ht0 := (div_eq_zero_iff.mp (show t.d / p = 0 from h)).resolve_right hp
      have ha := (ht.2.2 ht0).2
      rw [ht0] at ha
      exact ⟨hb, by rw [h]; exact ⟨ha.1.divide_zero,ha.2.divide_zero⟩⟩
  refine ⟨A.value u, A.expansion_term outer hu, ?_⟩
  simp only [value, coeff, u, mul_pow, hc', A.P.divide_pow hm, A.Q.divide_pow hn,
    A.X.divide_pow hi, A.Y.divide_pow hj, A.Z.divide_pow hd.inGrid]

include M in
theorem perfect_extended [CharP F p] : PerfectRing (A.extended outer) p := by
  have : CharP (A.extended outer) p := ((A.extended outer).subtype.charP_iff (A.extended outer).subtype_injective p).mpr inferInstance
  apply PerfectRing.ofSurjective
  intro x
  have H : ∃ y ∈ A.extended outer, y ^ p = x.val := by
    refine A.expansion_induction outer (C := fun z => ∃ y ∈ A.extended outer, y ^ p = z)
      ⟨0, (A.extended outer).zero_mem, zero_pow (Fact.out : p.Prime).ne_zero⟩ ?_
      (root_term M outer) x.property
    rintro a b ⟨c,hc,rfl⟩ ⟨d,hd,rfl⟩
    exact ⟨c+d, (A.extended outer).add_mem hc hd, add_pow_char c d p⟩
  obtain ⟨y, hy, he⟩ := H
  exact ⟨⟨y, hy⟩, Subtype.ext he⟩

end Coords
end LocalPerfectoid.Sparse
