module

public import LocalPerfectoid.Questions.Q39.Shift
public import LocalPerfectoid.Questions.Q39.Transfer
public import TauCeti.RingTheory.Affinoid.PowerBounded

/-! # Classical points of finite support do not contribute in positive degree

If the value of a power-bounded scalar is supported on finitely many
classical points, it kills every positive chart class, before taking
any refinement. This includes the contributions from isolated maximal
minimal primes of nonreduced affinoids.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Isolated
open TauCeti TauCeti.Huber Change

variable {B α : Type} [CommRing B] {R : Subring B} {k m : ℕ}

theorem divide (f : α → B) (c : B)
    (hc : ∀ z ∈ (span R f) ^ m, c * z ∈ R) {z : B} (hz : z ∈ (span R f) ^ ((k + 1) * m)) :
    c * z ∈ (span R f) ^ (k * m) := by
  rw [Nat.succ_mul, pow_add, mul_comm] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha b hb
    rw [← mul_assoc]
    exact Submodule.smul_mem _ (⟨_, hc a ha⟩ : R) hb
  intro a b ha hb
  rw [mul_add]
  exact Submodule.add_mem _ ha hb

/-- The multiplier c itself need not belong to R. Its products with
degree-m monomials suffice to make insertion an integral primitive. -/
theorem kill_of_divide [Fintype α] (f : α → R) (a : α) (c : B)
    (hc : ∀ z ∈ (span R (R.subtype ∘ f)) ^ m, c * z ∈ R)
    (w : R) (hw : (w : B) = c * (f a : B) ^ m) (z : Level f k m) : w • z = 0 := by
  obtain ⟨x, rfl⟩ := (LinearMap.range (boundaries f m k)).mkQ_surjective z
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let F := R.subtype ∘ f
  let X := R.subtype ∘ x.val
  have hx : Layer R F m X := (layer_image f X).mpr ⟨x.val, x.property.1, rfl⟩
  have hy : Layer R F m (c • insertFirst a X) := by
    refine ⟨(hx.1.insert a).smul _, fun t ↦ ?_⟩
    exact divide F c hc (hx.2 (Fin.cons a t))
  obtain ⟨y, hym, hye⟩ := (layer_image f _).mp hy
  refine ⟨⟨y, hym⟩, Subtype.ext ?_⟩
  change differential (fun i ↦ f i ^ m) k y = w • x.val
  have hd : differential (fun i ↦ F i ^ m) _ X = 0 := by
    rw [show X = _ from rfl, show F = _ from rfl, ← coe_diff, LinearMap.mem_ker.mp x.property.2]
    rfl
  have h := contraction (fun i ↦ F i ^ m) a X
  rw [hd, show insertFirst a (0 : Cochains B α (k + 2)) = 0 from rfl] at h
  have he : R.subtype ∘ differential (fun i ↦ f i ^ m) k y =
      R.subtype ∘ (w • x.val) := by
    rw [coe_diff, hye, map_smul, ← sub_eq_zero.mp h.symm, ← mul_smul]
    funext t
    change (c * (f a : B) ^ m) * (x.val t : B) = (w : B) * (x.val t : B)
    rw [hw]
  exact funext fun t ↦ Subtype.ext (congrFun he t)

/-- Separate one classical point from a finite set. -/
theorem separate (x : MaximalSpectrum B) (s : Finset (MaximalSpectrum B)) (hx : x ∉ s) :
    ∃ t : B, t ∉ x.asIdeal ∧ ∀ y ∈ s, t ∈ y.asIdeal := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun h ↦ x.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
  | insert y s _ ih =>
    obtain ⟨hne, hxs⟩ := not_or.mp (mt Finset.mem_insert.mpr hx)
    have h : ¬y.asIdeal ≤ x.asIdeal :=
      fun h ↦ hne (MaximalSpectrum.ext (y.isMaximal.eq_of_le x.isMaximal.ne_top h).symm)
    obtain ⟨a, hay, hax⟩ := Set.not_subset.mp h
    obtain ⟨b, hbx, hbs⟩ := ih hxs
    refine ⟨a * b, (x.isMaximal.isPrime).mul_notMem hax hbx, ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact Ideal.mul_mem_right _ _ hay
    exact Ideal.mul_mem_left _ _ (hbs z hz)

/-- A scalar which agrees with e after multiplication by a prescribed
nonvanishing element at x and vanishes at every other point. -/
theorem single (e d : B) (x : MaximalSpectrum B) (s : Finset (MaximalSpectrum B))
    (hx : x ∉ s) (he : ∀ y : MaximalSpectrum B, y ≠ x → y ∉ s → e ∈ y.asIdeal)
    (hd : d ∉ x.asIdeal) :
    ∃ c : B, e - c * d ∈ x.asIdeal ∧ ∀ y : MaximalSpectrum B, y ≠ x → c ∈ y.asIdeal := by
  obtain ⟨t, ht, hs⟩ := separate x s hx
  obtain ⟨v, u, hu, hv⟩ := x.isMaximal.exists_inv (x.isMaximal.isPrime.mul_notMem ht hd)
  refine ⟨v * (e * t), ?_, fun y hy ↦ Ideal.mul_mem_left _ _ ?_⟩
  · have eq : e - v * (e * t) * d = e * u := by
      calc
        _ = e * (1 - v * (t * d)) := by ring
        _ = _ := by rw [← hv, add_sub_cancel_left]
    rw [eq]
    exact Ideal.mul_mem_left _ _ hu
  by_cases h : y ∈ s
  · exact Ideal.mul_mem_left _ _ (hs y h)
  exact Ideal.mul_mem_right _ _ (he y hy h)

theorem finite_support [IsNoetherianRing B] (e : B)
    (he : ∀ p ∈ minimalPrimes B, ¬p.IsMaximal → e ∈ p) :
    {x : MaximalSpectrum B | e ∉ x.asIdeal}.Finite := by
  apply ((minimalPrimes.finite_of_isNoetherianRing B).preimage
    (f := MaximalSpectrum.asIdeal) (fun _ _ _ _ h ↦ MaximalSpectrum.ext h)).subset
  intro x hx
  obtain ⟨p, hp, hpx⟩ := Ideal.exists_minimalPrimes_le (J := x.asIdeal) bot_le
  have hpm : p.IsMaximal := by
    by_contra h
    exact hx (hpx (he p hp h))
  change x.asIdeal ∈ minimalPrimes B
  rw [← hpm.eq_of_le x.isMaximal.ne_top hpx]
  exact hp

section Affinoid

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    (hA : IsAffinoidAlgebra K A)

local notation "O" => powerBoundedSubring A

variable {π : powerBoundedSubring A} {f : α → powerBoundedSubring A}

include hA

omit [IsUltrametricDist A] [CompleteSpace A] in
theorem words_le (x : MaximalSpectrum A) (g : α → A) (a : α)
    (ha : ∀ i, pointNorm K x (g i) ≤ pointNorm K x (g a)) (t : Fin m → α) :
    pointNorm K x (words g m t) ≤ pointNorm K x (g a ^ m) := by
  induction m with
  | zero => simp [words]
  | succ n ih =>
    rw [words, Fin.prod_univ_succ, pow_succ', hA.pointNorm_mul, hA.pointNorm_mul]
    exact mul_le_mul (ha _) (ih (t ∘ Fin.succ)) (pointNorm_nonneg _) (pointNorm_nonneg _)

theorem divides (x : MaximalSpectrum A) (g : α → A) (a : α)
    (ha : ∀ i, pointNorm K x (g i) ≤ pointNorm K x (g a)) (c : A)
    (hc : pointNorm K x (c * g a ^ m) ≤ 1)
    (ho : ∀ y : MaximalSpectrum A, y ≠ x → c ∈ y.asIdeal) :
    ∀ z ∈ (span O g) ^ m, c * z ∈ O := by
  intro z hz
  rw [← span_words'] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, rfl⟩ := hz
    rw [mem_powerBoundedSubring, hA.isPowerBounded_iff_forall_pointNorm_le_one]
    intro y
    rw [hA.pointNorm_mul]
    by_cases he : y = x
    · subst y
      rw [hA.pointNorm_mul] at hc
      exact (mul_le_mul_of_nonneg_left (words_le hA x g a ha t) (pointNorm_nonneg _)).trans hc
    rw [hA.pointNorm_eq_zero_iff.mpr (ho y he), zero_mul]
    exact zero_le_one
  | zero => rw [mul_zero]; exact (O).zero_mem
  | add _ _ _ _ ix iy => rw [mul_add]; exact (O).add_mem ix iy
  | smul r _ _ ih => rw [mul_smul_comm]; exact (O).mul_mem r.property ih

omit [CompleteSpace A] in
theorem best [Fintype α] [Nonempty α] (hπ : IsUnit (π : A))
    (hf : Admissible f π) (x : MaximalSpectrum A) :
    ∃ a, (f a : A) ∉ x.asIdeal ∧ ∀ i, pointNorm K x (f i : A) ≤ pointNorm K x (f a : A) := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun i ↦ pointNorm K x (f i : A))
    Finset.univ_nonempty
  refine ⟨a, ?_, fun i ↦ ha i (Finset.mem_univ i)⟩
  intro he
  have hle : ideal f ≤ Ideal.comap (O).subtype x.asIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi := ha i (Finset.mem_univ i)
    rw [hA.pointNorm_eq_zero_iff.mpr he] at hi
    exact hA.pointNorm_eq_zero_iff.mp (le_antisymm hi (pointNorm_nonneg _))
  obtain ⟨N, hN⟩ := hf
  exact x.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_comap.mp (hle hN))
    (by rw [map_pow]; exact hπ.pow N))

theorem invisible (e : O) (he : ∀ x : MaximalSpectrum A, (e : A) ∈ x.asIdeal)
    (w : O) (hw : IsUnit (w : A)) : w ∣ e := by
  have hc : e.val * (hw.unit⁻¹ : Aˣ).val ∈ O := by
    rw [mem_powerBoundedSubring, hA.isPowerBounded_iff_forall_pointNorm_le_one]
    intro y
    rw [hA.pointNorm_mul, hA.pointNorm_eq_zero_iff.mpr (he y), zero_mul]
    exact zero_le_one
  refine ⟨⟨_, hc⟩, Subtype.ext ?_⟩
  change (e : A) = (w : A) * ((e : A) * _)
  rw [mul_left_comm, hw.mul_val_inv, mul_one]

variable [Fintype α] [Nonempty α] (hπ : IsUnit (π : A)) (hf : Admissible f π)

include hπ hf in
theorem finite_level (z : Level f k m) (s : Finset (MaximalSpectrum A))
    (e : O) (he : ∀ y : MaximalSpectrum A, y ∉ s → (e : A) ∈ y.asIdeal) :
    e • z = 0 := by
  classical
  induction s using Finset.induction_on generalizing e with
  | empty =>
    obtain ⟨n, hn⟩ := hf
    have ht := level_annihilator f hn z
    obtain ⟨c, hc⟩ := invisible hA e (fun y ↦ he y (by simp)) _
      (show IsUnit ((↑(π ^ (n * max m ((m - 1) * Fintype.card α + 1)) : O)) : A) by
        rw [Subring.coe_pow]; exact hπ.pow _)
    rw [hc, mul_comm, mul_smul, ht, smul_zero]
  | insert x s hxs ih =>
    obtain ⟨a, ha, hm⟩ := best hA hπ hf x
    have hd : (f a : A) ^ m ∉ x.asIdeal :=
      (x.asIdeal.primeCompl).pow_mem ha m
    obtain ⟨c, hc, hy⟩ := single e.val ((f a : A) ^ m) x s hxs
      (fun y hy hs ↦ he y (by simp [hy, hs])) hd
    have hnorm : pointNorm K x (c * (f a : A) ^ m) ≤ 1 := by
      rw [← pointNorm_eq_of_sub_mem hc]
      exact hA.isPowerBounded_iff_forall_pointNorm_le_one.mp
        (mem_powerBoundedSubring.mp e.property) x
    have hdiv := divides hA x ((O).subtype ∘ f) a hm c hnorm hy
    let w : O := ⟨_, hdiv _ ((span O ((O).subtype ∘ f)).pow_mem_pow
      (Submodule.subset_span (Set.mem_range_self a)) m)⟩
    have hw : (w : A) = c * (f a : A) ^ m := rfl
    have hz := kill_of_divide f a c hdiv w hw z
    have hzero : (e - w) • z = 0 := by
      apply ih
      intro y hs
      change e.val - w.val ∈ y.asIdeal
      rw [hw]
      by_cases h : y = x
      · subst y; exact hc
      exact y.asIdeal.sub_mem (he y (by simp [h, hs])) (Ideal.mul_mem_right _ _ (hy y h))
    rwa [sub_smul, hz, sub_zero] at hzero

include hπ hf in
theorem finite_chart (e : O) (he : {x : MaximalSpectrum A | (e : A) ∉ x.asIdeal}.Finite)
    (z : H f k) : e • z = 0 := by
  classical
  obtain ⟨u, rfl⟩ := (comparison_bijective f _).2 z
  obtain ⟨m, y, rfl⟩ := Module.DirectLimit.exists_of u
  have h : e • y = 0 := finite_level hA hπ hf y he.toFinset e
    (fun a ha ↦ by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using ha)
  rw [← map_smul, ← map_smul, h, map_zero, map_zero]

include hπ hf in
/-- No loss of exponent, even in the presence of nilpotents. -/
theorem annihilates (e : O)
    (he : ∀ p ∈ minimalPrimes A, ¬p.IsMaximal → (e : A) ∈ p) (z : H f k) : e • z = 0 := by
  have := hA.isNoetherianRing
  exact finite_chart hA hπ hf e (finite_support e.val he) z

end Affinoid

end ScottishThirtyNine.Charts.Isolated
end
