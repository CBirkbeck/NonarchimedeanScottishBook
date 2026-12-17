module
public import LocalPerfectoid.Questions.Q20.TamePrecision

/-! # Integral seminormal algebras spanned by tame radicals -/

@[expose] public section
namespace ScottishTwenty.Tame
open TauCeti TauCeti.Huber TauCeti.Perfectoid Kummer Finset

variable {p : ℕ} [hp : Fact p.Prime] {S T B : Type} [CommRing S] [CommRing T]
  [CommRing B] [Algebra T B] [IsIntegrallyClosedIn T B] [IsIntegralPerfectoid p S]

/-- No restriction on the number of summands is required. -/
theorem sum_surjective (j : S →+* T) (hB : IsUnit (p : B)) (hs : SwanSeminormal T)
    {m : ℕ} (hm : 0 < m) (hmp : m.Coprime p)
    (h : ∀ b : T, ∃ (n : ℕ) (x : Fin n → T), (∑ i, x i) = b ∧
      ∀ i, ∃ f, x i ^ m = j f) :
    ∀ x : T, ∃ y : T, (p : T) ∣ x - y ^ p := by
  obtain ⟨D⟩ := data_of_integral p S
  obtain ⟨n, hn⟩ := precision D j hB hs hm hmp
  apply Split.change_precision (u := j (D.t (n + 1))) (dvd_refl _) _ (p ^ n)
  · rw [← map_pow, D.roots, ← map_pow, ← map_natCast j]
    exact map_dvd _ (D.dvd_t n)
  rw [← map_pow, D.roots]
  have hv : j (D.t n) ∣ (p : T) := by
    rw [← map_natCast j]
    exact map_dvd _ ((dvd_pow_self _ (pow_ne_zero _ hp.out.ne_zero)).trans (D.t_dvd n))
  intro b
  obtain ⟨l, x, rfl, hx⟩ := h b
  change Good p (j (D.t n)) (∑ i, x i)
  suffices hh : ∀ U : Finset (Fin l), Good p (j (D.t n)) (∑ i ∈ U, x i) from hh univ
  intro U
  induction U using Finset.induction_on with
  | empty => exact ⟨0, by rw [sum_empty, zero_pow hp.out.ne_zero, sub_self]; exact dvd_zero _⟩
  | @insert i U hi ih =>
    rw [sum_insert hi]
    exact Good.add hp.out hv (hn _ (hx i)) ih

section
variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A] [Algebra A B]
local notation "S₀" => powerBoundedSubring A
local notation "T₀" => plus A B

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
lemma swan_plus (hs : SwanSeminormal B) : SwanSeminormal (T₀) := by
  intro x y h
  obtain ⟨z, hz, hz'⟩ := hs x.val y.val (congrArg Subtype.val h)
  have hi : IsIntegral (S₀) z := IsIntegral.of_pow (by decide : 0 < 2)
    (by rw [hz]; exact x.property)
  exact ⟨⟨z, hi⟩, Subtype.ext hz, Subtype.ext hz'⟩

variable [Algebra.IsIntegral A B]

/-- The completion assertion for a uniform tame exponent. The radicands may
vanish, including on entire components, and may vary with the element. -/
theorem perfectoid_sum (hu : IsUnit (p : A)) (hs : SwanSeminormal B)
    {m : ℕ} (hm : 0 < m) (hmp : m.Coprime p)
    (h : ∀ b : T₀, ∃ (n : ℕ) (x : Fin n → T₀), (∑ i, x i) = b ∧
      ∀ i, ∃ f, x i ^ m = algebraMap (S₀) (T₀) f)
    (w : S₀) (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion B w p hw := by
  have hB : IsUnit (p : B) := by rw [← map_natCast (algebraMap A B)]; exact hu.map _
  obtain ⟨v, hv, hd, _⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (p := p) (R := A)
  apply completion_of_surjective B w hw v hv hd
  intro x
  obtain ⟨y, hy⟩ := sum_surjective (algebraMap (S₀) (T₀)) hB (swan_plus hs) hm hmp h x
  refine ⟨y, dvd_trans ?_ hy⟩
  simpa only [parameter, map_pow, map_natCast] using map_dvd (algebraMap (S₀) (T₀)) hd

end
end ScottishTwenty.Tame
end
