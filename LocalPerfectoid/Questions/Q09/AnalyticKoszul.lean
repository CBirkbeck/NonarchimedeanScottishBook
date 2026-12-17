module

public import LocalPerfectoid.Questions.Q30.ThirtyFlat

/-! # Gluing finitely many equations along a binary cut -/

@[expose] public section
noncomputable section

namespace ScottishNine.Analytic

open ScottishThirty.Patching

variable {ι A B C D : Type} [Fintype ι] [CommRing A] [CommRing B] [CommRing C] [CommRing D]

/-- First Koszul exactness. Writing out the alternating generators avoids
dividing by two or imposing a linear order on the indices. -/
def Syzygy (d : ι → A) : Prop :=
  ∀ c : ι → A, ∑ i, d i * c i = 0 → ∃ w : ι → ι → A,
    ∀ i, c i = ∑ j, (w i j - w j i) * d j

theorem alternating_zero (d : ι → A) (w : ι → ι → A) :
    ∑ i, d i * ∑ j, (w i j - w j i) * d j = 0 := by
  simp only [Finset.mul_sum, sub_mul, mul_sub, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem span_iff (d : ι → A) (x : A) :
    x ∈ Ideal.span (Set.range d) ↔ ∃ c : ι → A, ∑ i, d i * c i = x := by
  simp_rw [mul_comm (d _)]
  exact Submodule.mem_span_range_iff_exists_fun A

variable {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}
    {a : ι → A} {b : ι → B} {c : ι → C} {d : ι → D}

/-- The only use of first Koszul exactness. Given a linear relation on
each side with matching values, adjust their coefficients by Koszul
relations to make them agree. -/
theorem glued_span (H : Cut l r p q) (el : ∀ i, l (a i) = b i)
    (er : ∀ i, r (a i) = c i) (ep : ∀ i, p (b i) = d i)
    (eq : ∀ i, q (c i) = d i) (hd : Syzygy d) (x : A)
    (hb : l x ∈ Ideal.span (Set.range b)) (hc : r x ∈ Ideal.span (Set.range c)) :
    x ∈ Ideal.span (Set.range a) := by
  obtain ⟨u, hu⟩ := (span_iff _ _).mp hb
  obtain ⟨v, hv⟩ := (span_iff _ _).mp hc
  obtain ⟨w, hw⟩ := hd (fun i ↦ p (u i) - q (v i)) (by
    have h : p (∑ i, b i * u i) = q (∑ i, c i * v i) := by rw [hu, hv, H.comm]
    simp only [map_sum, map_mul, ep, eq] at h
    simp only [mul_sub, Finset.sum_sub_distrib, h, sub_self])
  choose s t hst using fun i j ↦ H.diff (w i j)
  let U i := ∑ j, (s i j - s j i) * b j
  let V i := ∑ j, (t i j - t j i) * c j
  have he (i) : p (u i - U i) = q (v i - V i) := by
    rw [map_sub, map_sub, sub_eq_sub_iff_sub_eq_sub, hw]
    simp only [U, V, map_sum, map_mul, map_sub, ep, eq, ← Finset.sum_sub_distrib, ← sub_mul, ← hst]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  choose z hz hz' using fun i ↦ H.glue _ _ (he i)
  refine (span_iff _ _).mpr ⟨z, H.sep _ _ ?_ ?_⟩
  · simp only [map_sum, map_mul, el, hz, mul_sub, Finset.sum_sub_distrib, hu]
    exact sub_eq_self.mpr (alternating_zero b s)
  · simp only [map_sum, map_mul, er, hz', mul_sub, Finset.sum_sub_distrib, hv]
    exact sub_eq_self.mpr (alternating_zero c t)

end ScottishNine.Analytic

end
