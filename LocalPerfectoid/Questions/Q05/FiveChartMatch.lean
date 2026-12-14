module

public import LocalPerfectoid.Questions.Q05.FiveBasic
public import LocalPerfectoid.Shared.NineBound
public import LocalPerfectoid.Shared.NineChart
public import LocalPerfectoid.Shared.NineQuestion
import Mathlib.Tactic.Ring

@[expose] public section
namespace ScottishFive
open TauCeti.Huber TauCeti.Localization ScottishNine ScottishBookQuestions
open scoped nonZeroDivisors
noncomputable section

/-- If an integral model embeds in a ring in which p is invertible and clears
denominators elementwise, the integral divisibility and bounded powers
criteria are equivalent. -/
theorem controlled_iff_image {D J : Type*} [CommRing D] [CommRing J]
    (p : ℕ) (f : D →+* J) (hf : Function.Injective f) (hp : IsUnit (p:J))
    (hc : ∀ z : J, ∃ k : ℕ, (p:J)^k*z ∈ f.range) :
    Controlled p D ↔ ∃ n : ℕ, ∀ z : J,
      (∃ d : ℕ, ∀ m : ℕ, (p:J)^d*z^m ∈ f.range) → (p:J)^n*z ∈ f.range := by
  have he (k : ℕ) (x : D) (z : J) (hx : f x = (p:J)^k*z) (d : ℕ) :
      (p:D)^k ∣ (p:D)^d*x ↔ (p:J)^d*z ∈ f.range := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, (hp.pow k).mul_left_cancel ?_⟩
      have h := congrArg f hy
      rw [map_mul, map_mul, map_pow, map_pow, map_natCast, hx, mul_left_comm] at h
      exact h.symm
    · rintro ⟨y, hy⟩
      refine ⟨y, hf ?_⟩
      rw [map_mul, map_mul, map_pow, map_pow, map_natCast, hx, hy, mul_left_comm]
  have he' (k : ℕ) (x : D) (z : J) (hx : f x = (p:J)^k*z) :
      BoundedPowers p k x ↔ ∃ d : ℕ, ∀ m : ℕ, (p:J)^d*z^m ∈ f.range := by
    unfold BoundedPowers
    apply exists_congr
    intro d
    apply forall_congr'
    intro m
    exact he _ _ _ (by rw [map_pow, hx, mul_pow, pow_mul]) d
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, fun z hz => ?_⟩
    obtain ⟨k, x, hx⟩ := hc z
    exact (he k x z hx n).mp (hn k x ((he' k x z hx).mpr hz))
  · rintro ⟨n, hn⟩
    refine ⟨n, fun k x hx => ?_⟩
    obtain ⟨u, hu⟩ := hp.pow k
    let z := (↑(u⁻¹):J) * f x
    have hz : f x = (p:J)^k*z := by rw [← hu]; simp [z]
    exact (he k x z hz n).mpr (hn z ((he' k x z hz).mp hx))

section
variable (H : Type*) [CommRing H] (p : ℕ)
variable {A : Type*} [CommRing A] [TopologicalSpace A] [Algebra H A]
  [IsLocalization.Away (p:H) A]

include H in
omit [TopologicalSpace A] in
private theorem unit_p : IsUnit (p:A) := by
  simpa using (IsLocalization.Away.algebraMap_isUnit (S := A) (p:H))

private lemma chart_clear (P : PairOfDefinition A)
    (hP : P.ringOfDefinition = (algebraMap H A).range)
    (hI : P.idealOfDefinition = Ideal.span {(p:P.ringOfDefinition)})
    (T : Set A) (s : A) (J : Type*) [CommRing J] [Algebra A J] [IsLocalization.Away s J]
    (hd : P.HasDenominatorPower T s J) (z : J) :
    ∃ k : ℕ, (p:J)^k*z ∈ P.locSubring T s J := by
  obtain ⟨N, hN⟩ := (P.hasDenominatorPower_iff T s J).mp hd
  have hc : (divBy ((p:A)^N) s : J) ∈ P.locSubring T s J := by
    have hh := hN ((p:P.ringOfDefinition)^N) (Ideal.pow_mem_pow
      (show (p:P.ringOfDefinition) ∈ P.idealOfDefinition by rw [hI]; exact Ideal.subset_span rfl) N)
    simpa using hh
  obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj s z
  obtain ⟨k, x, hx⟩ := IsLocalization.Away.surj (p:H) a
  have ha' : algebraMap A J (algebraMap H A x) ∈ P.locSubring T s J :=
    P.algebraMap_mem_locSubring _ _ _ (by rw [hP]; exact ⟨x,rfl⟩)
  refine ⟨N*m+k, ?_⟩
  have he : (p:J)^(N*m+k)*z =
      (divBy ((p:A)^N) s : J)^m * algebraMap A J (algebraMap H A x) := by
    apply ((IsLocalization.Away.algebraMap_isUnit (S := J) s).pow m).mul_right_cancel
    rw [mul_assoc, ha, ← hx, map_mul, map_pow, map_natCast, map_natCast, mul_right_comm,
      ← mul_pow, divBy_mul_algebraMap, map_pow,
      map_natCast, pow_add, pow_mul]
    ring
  rw [he]
  exact mul_mem (pow_mem hc _) ha'
private lemma chart_image (hp : (p:H) ∈ nonZeroDivisors H)
    (P : PairOfDefinition A) (hP : P.ringOfDefinition = (algebraMap H A).range)
    (T : Finset A) (s : A) (U : Finset H) (r : H)
    (u : A) (hu : IsUnit u) (hr : algebraMap H A r = u*s)
    (hU : (algebraMap H A) '' (U : Set H) = (fun a => u*a) '' (T : Set A))
    (J : Type*) [CommRing J] [Algebra A J] [IsLocalization.Away s J] :
    ∃ f : chart U r →+* J, Function.Injective f ∧ f.range = P.locSubring T s J := by
  have h₁ : IsLocalization.Away (u*s) J :=
    IsLocalization.Away.mul_of_isUnit' u s (hu.map (algebraMap A J))
  have h₂ : IsLocalization.Away (algebraMap H A r) J := hr.symm ▸ h₁
  let φ := IsLocalization.Away.map (Localization.Away r) J (algebraMap H A) r
  have hinj : Function.Injective φ := by
    have : IsLocalization (Submonoid.map (algebraMap H A) (Submonoid.powers r)) J := by
      rw [Submonoid.map_powers]
      exact h₂
    exact IsLocalization.map_injective_of_injective (Submonoid.powers r)
      (Localization.Away r) J (IsLocalization.injective A
        (Submonoid.powers_le.mpr hp))
  let f : chart U r →+* J := φ.comp (chart U r).val.toRingHom
  have hd (b : H) (a : A) (ha : algebraMap H A b = u*a) :
      φ (divBy b r) = divBy a s := by
    apply (IsLocalization.Away.algebraMap_isUnit (S := J) (algebraMap H A r)).mul_left_cancel
    rw [RingHom.awayMap_divBy, algebraMap_mul_divBy, ha, hr, map_mul, map_mul,
      mul_assoc, algebraMap_mul_divBy]
  refine ⟨f, hinj.comp (show Function.Injective (chart U r).val.toRingHom
    from Subtype.val_injective), le_antisymm ?_ ?_⟩
  · rintro _ ⟨⟨y,hy⟩,rfl⟩
    change φ y ∈ P.locSubring T s J
    unfold chart at hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨⟨b,hb⟩,rfl⟩ := hy
      obtain ⟨a, ha, e⟩ := (Set.ext_iff.mp hU _).mp (Set.mem_image_of_mem _ hb)
      rw [hd b a e.symm]
      exact P.divBy_mem_locSubring _ _ _ ha
    | algebraMap a =>
      rw [IsLocalization.Away.map_eq]
      exact P.algebraMap_mem_locSubring _ _ _ (by rw [hP]; exact ⟨a,rfl⟩)
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  · apply (P.locSubring_le_iff _ _ _).mpr
    constructor
    · rw [hP]
      rintro _ ⟨a,rfl⟩
      exact ⟨algebraMap H (chart U r) a,
        IsLocalization.Away.map_eq (algebraMap H A) r _ _ a⟩
    · intro a ha
      obtain ⟨b,hb,e⟩ := (Set.ext_iff.mp hU _).mpr (Set.mem_image_of_mem _ ha)
      exact ⟨⟨divBy b r, Algebra.subset_adjoin ⟨⟨b,hb⟩,rfl⟩⟩, hd b a e⟩
variable [IsTopologicalRing A] [IsHuberRing A]

omit [IsHuberRing A] in
private theorem controlled_iff_chart (hp : (p:H) ∈ nonZeroDivisors H)
    (P : PairOfDefinition A) (hP : P.ringOfDefinition = (algebraMap H A).range)
    (hI : P.idealOfDefinition = Ideal.span {(p:P.ringOfDefinition)})
    (T : Finset A) (s : A) (hT : IsOpen (Ideal.span (T : Set A) : Set A))
    (U : Finset H) (r : H) (u : A) (hu : IsUnit u) (hr : algebraMap H A r = u*s)
    (hU : (algebraMap H A) '' (U : Set H) = (fun a => u*a) '' (T : Set A)) :
    Controlled p (chart U r) ↔
      IsUniform (P.completionLocObj T s (Localization.Away s)
        (P.hasDenominatorPower_of_isOpen_span T s _ hT)) := by
  obtain ⟨f,hf,he⟩ := chart_image H p hp P hP T s U r u hu hr hU (Localization.Away s)
  have h₁ : (p:A) ∈ P.ringOfDefinition := natCast_mem _ p
  have h₂ : P.idealOfDefinition = Ideal.span {⟨(p:A),h₁⟩} := by
    have e : (p:P.ringOfDefinition) = ⟨(p:A),h₁⟩ :=
      Subtype.ext (Subring.coe_natCast P.ringOfDefinition p)
    rw [hI, e]
  rw [completed_chart_uniform_iff P _ h₁ h₂ T s hT]
  simp only [map_natCast]
  have hpu : IsUnit (p : Localization.Away s) := by
    simpa using (unit_p H p (A := A)).map (algebraMap A (Localization.Away s))
  have hc := chart_clear H p P hP hI T s (Localization.Away s)
    (P.hasDenominatorPower_of_isOpen_span T s (Localization.Away s) hT)
  rw [← he] at hc ⊢
  exact controlled_iff_image p f hf hpu hc
/-- Clear one common denominator in the *whole* rational presentation.
All integral charts controlled implies uniformity of every completed chart. -/
theorem uniformCharts_of_controlled (hp : (p:H) ∈ nonZeroDivisors H)
    (P : PairOfDefinition A) (hP : P.ringOfDefinition = (algebraMap H A).range)
    (hI : P.idealOfDefinition = Ideal.span {(p:P.ringOfDefinition)})
    (h : ∀ (U : Finset H) (r : H), Controlled p (chart U r)) :
    UniformCharts P := by
  classical
  intro T s hT
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples (Submonoid.powers (p:H))
    (insert s T) (fun x => x)
  let u := algebraMap H A c.val
  have hu : IsUnit u := IsLocalization.map_units A c
  have hi (x : A) (hx : x ∈ insert s T) : u*x ∈ Set.range (algebraMap H A) := by
    have hh := hc x hx
    rw [Algebra.smul_def] at hh
    exact hh
  obtain ⟨r, hr⟩ := hi s (Finset.mem_insert_self ..)
  have hinj := IsLocalization.injective A (M := Submonoid.powers (p:H))
    (Submonoid.powers_le.mpr hp)
  let V := (fun a => u*a) '' (T:Set A)
  have hv : V ⊆ Set.range (algebraMap H A) := by
    rintro _ ⟨a,ha,rfl⟩
    exact hi a (Finset.mem_insert_of_mem ha)
  have hf : (algebraMap H A ⁻¹' V).Finite :=
    (T.finite_toSet.image (fun a => u*a)).preimage hinj.injOn
  obtain ⟨U,hU⟩ := hf.exists_finset_coe
  exact (controlled_iff_chart H p hp P hP hI T s hT U r u hu hr
    (by rw [hU]; exact Set.image_preimage_eq_of_subset hv)).mp (h U r)

/-- An integral presentation containing p among its numerators is rational
after inverting p. Failure of control survives completion of this chart. -/
theorem not_uniformCharts_of_not_controlled (hp : (p:H) ∈ nonZeroDivisors H)
    (P : PairOfDefinition A) (hP : P.ringOfDefinition = (algebraMap H A).range)
    (hI : P.idealOfDefinition = Ideal.span {(p:P.ringOfDefinition)})
    (U : Finset H) (r : H) (ht : (p:H) ∈ U) (h : ¬Controlled p (chart U r)) :
    ¬UniformCharts P := by
  classical
  intro hc
  let T := U.image (algebraMap H A)
  have hT : IsOpen (Ideal.span (T:Set A) : Set A) := by
    have hm : (p:A) ∈ Ideal.span (T:Set A) := by
      apply Ideal.subset_span
      exact Finset.mem_image.mpr ⟨_, ht, map_natCast _ _⟩
    rw [Ideal.eq_top_of_isUnit_mem _ hm (unit_p H p)]
    exact isOpen_univ
  apply h
  exact (controlled_iff_chart H p hp P hP hI T (algebraMap H A r) hT U r
    1 isUnit_one (one_mul _).symm (by simp [T])).mpr (hc _ _ hT)
end

end
end ScottishFive
