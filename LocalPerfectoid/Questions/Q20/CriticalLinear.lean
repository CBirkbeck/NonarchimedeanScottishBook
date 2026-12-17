module
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Simultaneous linear equations for a normalized polynomial model -/

@[expose] public section
namespace ScottishTwenty.Critical

variable {R ι : Type} [CommRing R] {I : Ideal R}

lemma coprime_eq {a b x y : R} (hc : IsCoprime a b) (ha : a * x = a * y) (hb : b * x = b * y) :
    x = y := by
  obtain ⟨u, v, h⟩ := hc
  calc
    x = (u * a + v * b) * x := by rw [h, one_mul]
    _ = (u * a + v * b) * y := by
      rw [add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ha, hb]
    _ = y := by rw [h, one_mul]

lemma pair {a b x y : R} (hc : IsCoprime a b) (hx : x ∈ I) (hy : y ∈ I)
    (he : a * y = b * x) : ∃ z ∈ I, a * z = x ∧ b * z = y := by
  obtain ⟨u, v, h⟩ := hc
  refine ⟨u * x + v * y, I.add_mem (I.mul_mem_left _ hx) (I.mul_mem_left _ hy), ?_, ?_⟩
  · linear_combination v * he + x * h
  · linear_combination -u * he + y * h

variable [Fintype ι] (d : R) (b c : ι → R)
    (hd : ∀ i, b i * c i = d)
    (hh : ∀ i j, i ≠ j → IsCoprime (b i) (b j))
    (hu : ∀ q : Ideal R, q.IsMaximal → d ∈ q → ∃ i, c i ∉ q)

include hu in
private lemma generate : ∃ u : R, ∃ w : ι → R, u * d + ∑ i, w i * c i = 1 := by
  classical
  let e : Option ι → R := (Option.elim · d c)
  have ht : Ideal.span (Set.range e) = ⊤ := by
    by_contra h
    obtain ⟨q, hq, hqq⟩ := Ideal.exists_le_maximal _ h
    have hm (i : Option ι) : e i ∈ q := hqq (Ideal.subset_span (Set.mem_range_self i))
    obtain ⟨i, hi⟩ := hu q hq (hm none)
    exact hi (hm (some i))
  have h1 : (1 : R) ∈ Ideal.span (Set.range e) := by rw [ht]; trivial
  obtain ⟨w, hw⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  rw [Fintype.sum_option] at hw
  exact ⟨w none, fun i ↦ w (some i), hw⟩

include hd hh hu in
theorem simultaneous {x : R} {y : ι → R} (hx : x ∈ I) (hy : ∀ i, y i ∈ I)
    (he : ∀ i, b i * y i = x) :
    ∃ z ∈ I, d * z = x ∧ ∀ i, c i * z = y i := by
  obtain ⟨u, w, hw⟩ := generate d c hu
  have he' (i : ι) : d * y i = c i * x := by rw [← he i, ← hd i]; ring
  have hcc (i j : ι) : c i * y j = c j * y i := by
    by_cases h : i = j
    · rw [h]
    apply coprime_eq (hh i j h)
    · rw [← mul_assoc, hd, he', mul_left_comm, he]
    · rw [← mul_assoc (b j) (c j), hd, he', mul_left_comm, he]
  refine ⟨u * x + ∑ i, w i * y i, I.add_mem (I.mul_mem_left _ hx)
    (I.sum_mem (fun i _ ↦ I.mul_mem_left _ (hy i))), ?_, ?_⟩
  · conv_rhs => rw [← one_mul x, ← hw, add_mul, Finset.sum_mul]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    exact Finset.sum_congr rfl (fun i _ ↦ by rw [mul_left_comm, he', mul_assoc])
  intro i
  conv_rhs => rw [← one_mul (y i), ← hw, add_mul, Finset.sum_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · rw [mul_left_comm, ← he', mul_assoc]
  exact Finset.sum_congr rfl (fun j _ ↦ by rw [mul_left_comm, hcc, mul_assoc])

include hu in
theorem unique {x y : R} (hx : d * x = d * y) (hy : ∀ i, c i * x = c i * y) : x = y := by
  obtain ⟨u, w, hw⟩ := generate d c hu
  conv_lhs => rw [← one_mul x, ← hw, add_mul, Finset.sum_mul]
  conv_rhs => rw [← one_mul y, ← hw, add_mul, Finset.sum_mul]
  simp only [mul_assoc, hx, hy]

lemma van {x y : R} (hI : I ^ 2 = ⊥) (hx : x ∈ I) (hy : y ∈ I) : x * y = 0 :=
  ((pow_two I).symm.trans hI).le (Ideal.mul_mem_mul hx hy)

lemma sq {x : R} (hI : I ^ 2 = ⊥) (hx : x ∈ I) : x ^ 2 = 0 := hI.le (Ideal.pow_mem_pow hx 2)

end ScottishTwenty.Critical
end
