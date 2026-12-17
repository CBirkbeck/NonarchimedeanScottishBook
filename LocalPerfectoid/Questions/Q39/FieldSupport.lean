module
public import LocalPerfectoid.Questions.Q39.Components
public import LocalPerfectoid.Questions.Q39.Intrinsic

/-! # Discarding isolated field components of non-strict affinoids -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Isolated
open TauCeti TauCeti.Huber Change Intrinsic

namespace FieldComponent
variable {A α : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsTateRing A] [IsNoetherianRing A] {k m : ℕ}
local notation "O" => powerBoundedSubring A

/-- Support is allowed only at the zero-dimensional components. -/
def Supported (a : A) := ∀ p ∈ minimalPrimes A, ¬p.IsMaximal → a ∈ p

variable (v : ∀ x : MaximalSpectrum A, MulRingSeminorm (A ⧸ x.asIdeal))
    (hzero : ∀ x y, y ≠ 0 → v x y ≠ 0)
    (hb : ∀ x y, IsPowerBounded y ↔ v x y ≤ 1)
    {π : powerBoundedSubring A} {f : α → powerBoundedSubring A}

def value (x : MaximalSpectrum A) (a : A) := v x (Ideal.Quotient.mk _ a)

omit [IsNoetherianRing A] [IsTateRing A] [TopologicalSpace A] [IsTopologicalRing A] in
lemma value_nonneg (x : MaximalSpectrum A) (a : A) : 0 ≤ value v x a := apply_nonneg _ _

include hzero in
omit [IsNoetherianRing A] [IsTateRing A] [TopologicalSpace A] [IsTopologicalRing A] in
lemma value_zero (x : MaximalSpectrum A) {a : A} : value v x a = 0 ↔ a ∈ x.asIdeal := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨fun h ↦ Classical.byContradiction fun hn ↦ hzero x _ hn h, fun h ↦ by
    rw [value, h, map_zero]⟩

include hb in
theorem detect {a : A} (ha : Supported a) (h : ∀ x, value v x a ≤ 1) : a ∈ O := by
  rw [mem_powerBoundedSubring, powerBounded_iff_minimal]
  intro p hp
  by_cases hm : p.IsMaximal
  · exact (hb ⟨p, hm⟩ _).mpr (h ⟨p, hm⟩)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (ha p hp hm)]
  exact isPowerBounded_zero

include hb in
theorem bound {a : A} (ha : Supported a) (hp : a ∈ O) (x : MaximalSpectrum A) :
    value v x a ≤ 1 := by
  obtain ⟨p, h, hp'⟩ := Ideal.exists_minimalPrimes_le (J := x.asIdeal) bot_le
  by_cases hm : p.IsMaximal
  · have he := hm.eq_of_le x.isMaximal.ne_top hp'
    subst p
    exact (hb x _).mp ((powerBounded_iff_minimal a).mp (mem_powerBoundedSubring.mp hp) _ h)
  rw [value, Ideal.Quotient.eq_zero_iff_mem.mpr (hp' (ha p h hm)), map_zero]
  exact zero_le_one

omit [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A] [IsNoetherianRing A] in
lemma value_mul (x : MaximalSpectrum A) (a b : A) :
    value v x (a * b) = value v x a * value v x b := by simp [value]

omit [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A] [IsNoetherianRing A] in
theorem words_le (x : MaximalSpectrum A) (g : α → A) (a : α)
    (ha : ∀ i, value v x (g i) ≤ value v x (g a)) (t : Fin m → α) :
    value v x (words g m t) ≤ value v x (g a ^ m) := by
  induction m with
  | zero => simp [words]
  | succ n ih =>
    rw [words, Fin.prod_univ_succ, pow_succ', value_mul, value_mul]
    exact mul_le_mul (ha _) (ih (t ∘ Fin.succ)) (value_nonneg _ _ _) (value_nonneg _ _ _)

include hb hzero in
theorem divisibility (x : MaximalSpectrum A) (g : α → A) (a : α)
    (ha : ∀ i, value v x (g i) ≤ value v x (g a)) (c : A) (hs : Supported c)
    (hc : value v x (c * g a ^ m) ≤ 1)
    (ho : ∀ y : MaximalSpectrum A, y ≠ x → c ∈ y.asIdeal) :
    ∀ z ∈ (span O g) ^ m, c * z ∈ O := by
  intro z hz
  rw [← span_words'] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, rfl⟩ := hz
    apply detect v hb (fun p hp hn ↦ Ideal.mul_mem_right _ _ (hs p hp hn))
    intro y
    rw [value_mul]
    by_cases he : y = x
    · subst y
      rw [value_mul] at hc
      exact (mul_le_mul_of_nonneg_left (words_le v x g a ha t) (value_nonneg _ _ _)).trans hc
    rw [(value_zero v hzero y).mpr (ho y he), zero_mul]
    exact zero_le_one
  | zero => rw [mul_zero]; exact (O).zero_mem
  | add _ _ _ _ ix iy => rw [mul_add]; exact (O).add_mem ix iy
  | smul r _ _ ih => rw [mul_smul_comm]; exact (O).mul_mem r.property ih

omit [IsNoetherianRing A] [IsTateRing A] [TopologicalSpace A] [IsTopologicalRing A] in
private theorem select (e : A) (hs : Supported e) (d : A) (x : MaximalSpectrum A)
    (s : Finset (MaximalSpectrum A)) (hx : x ∉ s)
    (he : ∀ y : MaximalSpectrum A, y ≠ x → y ∉ s → e ∈ y.asIdeal)
    (hd : d ∉ x.asIdeal) :
    ∃ c : A, e - c * d ∈ x.asIdeal ∧ Supported c ∧
      ∀ y : MaximalSpectrum A, y ≠ x → c ∈ y.asIdeal := by
  by_cases h : e ∈ x.asIdeal
  · exact ⟨0, by simpa using h, fun p _ _ ↦ p.zero_mem, fun y _ ↦ y.asIdeal.zero_mem⟩
  obtain ⟨c, hc, hy⟩ := single e (e * d) x s hx he (x.isMaximal.isPrime.mul_notMem h hd)
  exact ⟨c * e, by rwa [mul_assoc], fun p hp hn ↦ p.mul_mem_left _ (hs p hp hn),
    fun y h ↦ Ideal.mul_mem_right _ _ (hy y h)⟩

include hzero in
omit [IsNoetherianRing A] in
theorem best [Fintype α] [Nonempty α] (hπ : IsUnit (π : A))
    (hf : Admissible f π) (x : MaximalSpectrum A) :
    ∃ a, (f a : A) ∉ x.asIdeal ∧ ∀ i, value v x (f i : A) ≤ value v x (f a : A) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun i ↦ value v x (f i : A))
    Finset.univ_nonempty
  refine ⟨a, ?_, fun i ↦ ha i (Finset.mem_univ i)⟩
  intro he
  have hle : ideal f ≤ Ideal.comap (O).subtype x.asIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi := ha i (Finset.mem_univ i)
    rw [(value_zero v hzero x).mpr he] at hi
    exact (value_zero v hzero x).mp (le_antisymm hi (value_nonneg _ _ _))
  obtain ⟨N, hN⟩ := hf
  exact x.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_comap.mp (hle hN))
    (by rw [map_pow]; exact hπ.pow N))

include hb hzero in
theorem invisible (e : O) (hs : Supported e.val) (he : ∀ x : MaximalSpectrum A, (e : A) ∈ x.asIdeal)
    (w : O) (hw : IsUnit (w : A)) : w ∣ e := by
  have hc : e.val * (hw.unit⁻¹ : Aˣ).val ∈ O := by
    apply detect v hb (fun p hp hn ↦ Ideal.mul_mem_right _ _ (hs p hp hn))
    intro y
    rw [value_mul, (value_zero v hzero y).mpr (he y), zero_mul]
    exact zero_le_one
  refine ⟨⟨_, hc⟩, Subtype.ext ?_⟩
  change (e : A) = (w : A) * ((e : A) * _)
  rw [mul_left_comm, hw.mul_val_inv, mul_one]

variable [Fintype α] [Nonempty α] (hπ : IsUnit (π : A)) (hf : Admissible f π)

include hb hzero hπ hf in
theorem finite_level (z : Level f k m) (s : Finset (MaximalSpectrum A))
    (e : O) (hsu : Supported e.val) (he : ∀ y : MaximalSpectrum A, y ∉ s → (e : A) ∈ y.asIdeal) :
    e • z = 0 := by
  classical
  induction s using Finset.induction_on generalizing e with
  | empty =>
    obtain ⟨n, hn⟩ := hf
    have ht := level_annihilator f hn z
    obtain ⟨c, hc⟩ := invisible v hzero hb e hsu (fun y ↦ he y (by simp)) _
      (show IsUnit ((↑(π ^ (n * max m ((m - 1) * Fintype.card α + 1)) : O)) : A) by
        rw [Subring.coe_pow]; exact hπ.pow _)
    rw [hc, mul_comm, mul_smul, ht, smul_zero]
  | insert x s hxs ih =>
    obtain ⟨a, ha, hm⟩ := best v hzero hπ hf x
    have hd : (f a : A) ^ m ∉ x.asIdeal :=
      (x.asIdeal.primeCompl).pow_mem ha m
    obtain ⟨c, hc, hsc, hy⟩ := select e.val hsu ((f a : A) ^ m) x s hxs
      (fun y hy hs ↦ he y (by simp [hy, hs])) hd
    have hnorm : value v x (c * (f a : A) ^ m) ≤ 1 := by
      rw [value, ← Ideal.Quotient.eq.mpr hc]
      exact bound v hb hsu e.property x
    have hdiv := divisibility v hzero hb x ((O).subtype ∘ f) a hm c hsc hnorm hy
    let w : O := ⟨_, hdiv _ ((span O ((O).subtype ∘ f)).pow_mem_pow
      (Submodule.subset_span (Set.mem_range_self a)) m)⟩
    have hw : (w : A) = c * (f a : A) ^ m := rfl
    have hz := kill_of_divide f a c hdiv w hw z
    have hzero : (e - w) • z = 0 := by
      apply ih
      · intro p hp hn
        exact p.sub_mem (hsu p hp hn) (Ideal.mul_mem_right _ _ (hsc p hp hn))
      intro y hs
      change e.val - w.val ∈ y.asIdeal
      rw [hw]
      by_cases h : y = x
      · subst y; exact hc
      exact y.asIdeal.sub_mem (he y (by simp [h, hs])) (Ideal.mul_mem_right _ _ (hy y h))
    rwa [sub_smul, hz, sub_zero] at hzero

include hb hzero hπ hf in
theorem finite_chart (e : O) (hsu : Supported e.val)
    (he : {x : MaximalSpectrum A | (e : A) ∉ x.asIdeal}.Finite)
    (z : H f k) : e • z = 0 := by
  classical
  obtain ⟨u, rfl⟩ := (comparison_bijective f _).2 z
  obtain ⟨m, y, rfl⟩ := Module.DirectLimit.exists_of u
  have h : e • y = 0 := finite_level v hzero hb hπ hf y he.toFinset e hsu
    (fun a ha ↦ by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using ha)
  rw [← map_smul, ← map_smul, h, map_zero, map_zero]

include hb hzero hπ hf in
/-- No loss of exponent, even in the presence of nilpotents. -/
theorem annihilates (e : O)
    (he : ∀ p ∈ minimalPrimes A, ¬p.IsMaximal → (e : A) ∈ p) (z : H f k) : e • z = 0 := by
  exact finite_chart v hzero hb hπ hf e he (finite_support e.val he) z

end FieldComponent
end ScottishThirtyNine.Charts.Isolated
end
