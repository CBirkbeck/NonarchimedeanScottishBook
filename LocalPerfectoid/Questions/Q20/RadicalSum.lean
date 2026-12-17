module

public import LocalPerfectoid.Questions.Q20.TwentyAlgebra
import Mathlib.Tactic.Ring

/-! # Sums and intersections of radical ideals

If A/(I ∩ J) is Swan-seminormal, then A/(I + J) is reduced for radical
ideals I,J. Indeed compatible supported components of x² and x³ glue
to a supported component of x. This is an algebraic argument, requiring
neither a topology nor closedness of the ideals.
-/

@[expose] public section
namespace ScottishTwenty.Ordinary

variable {A : Type} [CommRing A] {I J K : Ideal A}

/-- The square and cube already suffice to split x. -/
theorem split_square_cube (hI : I.IsRadical) (hJ : J.IsRadical)
    (h : SwanSeminormal (A ⧸ (I ⊓ J))) {x : A}
    (h₂ : x ^ 2 ∈ I ⊔ J) (h₃ : x ^ 3 ∈ I ⊔ J) : x ∈ I ⊔ J := by
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp h₂
  obtain ⟨c, hc, d, hd, hf⟩ := Submodule.mem_sup.mp h₃
  let q := Ideal.Quotient.mk I
  have eb : q b = q x ^ 2 := by
    rw [← map_pow, ← he, map_add, show q a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
  have ed : q d = q x ^ 3 := by
    rw [← map_pow, ← hf, map_add, show q c = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hc, zero_add]
  let r := Ideal.Quotient.mk (I ⊓ J)
  have hbd : r b ^ 3 = r d ^ 2 := by
    rw [← map_pow, ← map_pow]
    apply Ideal.Quotient.eq.mpr
    refine ⟨Ideal.Quotient.eq.mp ?_, J.sub_mem (J.pow_mem_of_mem hb _ (by decide))
      (J.pow_mem_of_mem hd _ (by decide))⟩
    change q (b ^ 3) = q (d ^ 2)
    rw [map_pow, map_pow, eb, ed, pow_right_comm]
  obtain ⟨u, hu, hv⟩ := h (r b) (r d) hbd
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [← map_pow] at hu hv
  have h2 := Ideal.mem_inf.mp (Ideal.Quotient.eq.mp hu)
  have h3 := Ideal.mem_inf.mp (Ideal.Quotient.eq.mp hv)
  have hy : y ∈ J := hJ ⟨2, by simpa using J.add_mem h2.2 hb⟩
  have hx : x - y ∈ I := by
    have ey : q y ^ 2 = q x ^ 2 := by
      rw [← map_pow, ← eb]
      exact Ideal.Quotient.eq.mpr h2.1
    have ez : q y ^ 3 = q x ^ 3 := by
      rw [← map_pow, ← ed]
      exact Ideal.Quotient.eq.mpr h3.1
    refine hI ⟨3, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    change q ((x - y) ^ 3) = 0
    rw [map_pow, map_sub, show ∀ u v : A ⧸ I,
      (u - v) ^ 3 = 4 * (u ^ 3 - v ^ 3) - 3 * (u + v) * (u ^ 2 - v ^ 2) by intros; ring, ey, ez]
    simp
  exact Submodule.mem_sup.mpr ⟨x - y, hx, y, hy, sub_add_cancel _ _⟩

/-- One quotient assertion at the intersection suffices. -/
theorem radical_sum_of_inf (hI : I.IsRadical) (hJ : J.IsRadical)
    (h : SwanSeminormal (A ⧸ (I ⊓ J))) : (I ⊔ J).IsRadical := by
  rintro x ⟨n, hn⟩
  induction n with
  | zero =>
    rw [pow_zero] at hn
    simpa using (I ⊔ J).mul_mem_left x hn
  | succ n ih =>
    by_cases he : n = 0
    · simpa [he] using hn
    apply ih
    apply split_square_cube hI hJ h
    · rw [← pow_mul]
      exact (I ⊔ J).mem_of_dvd (pow_dvd_pow _ (by omega)) hn
    · rw [← pow_mul]
      exact (I ⊔ J).mem_of_dvd (pow_dvd_pow _ (by omega)) hn

variable (H : ∀ L : Ideal A, L.IsRadical → SwanSeminormal (A ⧸ L))
include H

theorem radical_sum (hI : I.IsRadical) (hJ : J.IsRadical) : (I ⊔ J).IsRadical :=
  radical_sum_of_inf hI hJ (H _ (hI.inf hJ))

theorem radical_inf_sup (hI : I.IsRadical) (hJ : J.IsRadical) (hK : K.IsRadical) :
    I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) := by
  refine le_antisymm ?_ (sup_le (inf_le_inf_left I le_sup_left) (inf_le_inf_left I le_sup_right))
  intro x hx
  obtain ⟨hi, hjk⟩ := Ideal.mem_inf.mp hx
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hjk
  apply radical_sum H (hI.inf hJ) (hI.inf hK)
  refine ⟨2, Submodule.mem_sup.mpr ⟨x * a, ⟨I.mul_mem_right a hi, J.mul_mem_left x ha⟩,
    x * b, ⟨I.mul_mem_right b hi, K.mul_mem_left x hb⟩, ?_⟩⟩
  rw [← mul_add, hab, sq]

theorem radical_sup_inf (hI : I.IsRadical) (hJ : J.IsRadical) (hK : K.IsRadical) :
    I ⊔ (J ⊓ K) = (I ⊔ J) ⊓ (I ⊔ K) := by
  rw [radical_inf_sup H (radical_sum H hI hJ) hI hK,
    inf_eq_right.mpr (show I ≤ I ⊔ J from le_sup_left), inf_comm (I ⊔ J) K,
    radical_inf_sup H hK hI hJ, ← sup_assoc,
    sup_eq_left.mpr (show K ⊓ I ≤ I from inf_le_right), inf_comm K J]

omit H in
theorem radical_finset_inf {ι : Type*} (s : Finset ι) (L : ι → Ideal A)
    (hL : ∀ i, (L i).IsRadical) : (s.inf L).IsRadical := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty]; exact le_top
  | insert i s _ ih => rw [Finset.inf_insert]; exact (hL i).inf ih

theorem radical_sup_finset_inf (hI : I.IsRadical) {ι : Type*} (s : Finset ι)
    (L : ι → Ideal A) (hL : ∀ i, (L i).IsRadical) :
    I ⊔ s.inf L = s.inf (fun i ↦ I ⊔ L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert,
      radical_sup_inf H hI (hL i) (radical_finset_inf s L hL), ih]

/-- Lift one coefficient satisfying finitely many radical conditions
modulo a radical ideal, with all conditions exact in the lift. -/
theorem radical_lift (hI : I.IsRadical) {ι : Type*} (s : Finset ι)
    (L : ι → Ideal A) (hL : ∀ i, (L i).IsRadical) (x : A)
    (hx : ∀ i ∈ s, x ∈ I ⊔ L i) :
    ∃ y : A, x - y ∈ I ∧ ∀ i ∈ s, y ∈ L i := by
  have he : x ∈ I ⊔ s.inf L := by
    rw [radical_sup_finset_inf H hI s L hL]
    exact Submodule.mem_finsetInf.mpr hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp he
  exact ⟨b, by simpa using ha, Submodule.mem_finsetInf.mp hb⟩

end ScottishTwenty.Ordinary
