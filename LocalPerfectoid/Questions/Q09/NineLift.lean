module

public import LocalPerfectoid.Shared.NineBound

@[expose] public section

/-! # Passing the denominator bound through a surjective map
The kernel is required to map onto each of its localisations. -/
namespace ScottishNine

open TauCeti.Localization IsLocalization.Away
variable {A R : Type*} [CommRing A] [CommRing R] (f : A →+* R)

private theorem chart_fraction (s t : A) :
    IsLocalization.Away.map (Localization.Away s) (Localization.Away (f s)) f s
      (divBy t s) = divBy (f t) (f s) := by
  apply (algebraMap_isUnit (S := Localization.Away (f s)) (f s)).mul_left_cancel
  rw [algebraMap_mul_divBy, ← IsLocalization.Away.map_eq f s (Localization.Away s)
    (Localization.Away (f s)) s, ← map_mul, algebraMap_mul_divBy, IsLocalization.Away.map_eq]

private theorem chart_kernel
    (hk : ∀ s a, f a = 0 → ∃ k : ℕ, ∃ b : A, s^k * (s * b - a) = 0)
    (T : Finset A) (s : A) (x : Localization.Away s)
    (hx : IsLocalization.Away.map (Localization.Away s) (Localization.Away (f s)) f s x = 0) :
    x ∈ chart T s := by
  let i := algebraMap A (Localization.Away s)
  let ρ := IsLocalization.Away.map (Localization.Away s) (Localization.Away (f s)) f s
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj s x
  have h0 := congrArg ρ ha.symm
  unfold ρ at h0
  rw [IsLocalization.Away.map_eq, map_mul, hx, zero_mul] at h0
  obtain ⟨⟨_, l, rfl⟩, hl⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (f s)) _ _).mp h0
  have hfa : f (s^l * a) = 0 := by rw [map_mul, map_pow]; exact hl
  obtain ⟨k,b,hb⟩ := hk (s^(l+n)) (s^l*a) hfa
  have hunit : IsUnit (i (s^(l+n))) := by
    rw [map_pow]
    exact algebraMap_pow_isUnit s _
  have he : i (s^(l+n)) * i b = i (s^l * a) := by
    apply sub_eq_zero.mp
    apply (hunit.pow k).mul_left_cancel
    rw [mul_zero, ← map_pow, ← map_mul, ← map_sub, ← map_mul, hb, map_zero]
  have he' : i (s^(l+n)) * x = i (s^l * a) := by
    rw [pow_add, map_mul, mul_assoc, map_pow i s n, mul_comm (i s ^ n), map_mul]
    exact congrArg (i (s^l) * ·) ha
  rw [hunit.mul_left_cancel (he'.trans he.symm)]
  exact (chart T s).algebraMap_mem _

theorem bound_of_quotient (hf : Function.Surjective f)
    (hk : ∀ s a, f a = 0 → ∃ k : ℕ, ∃ b : A, s^k * (s * b - a) = 0)
    (π : A) (T : Finset A) (s : A)
    (hb : ∀ (T' : Finset R), Bound (f π) T' (f s)) :
    Bound π T s := by
  classical
  let T' := T.image f
  let ρ := IsLocalization.Away.map (Localization.Away s) (Localization.Away (f s)) f s
  have hρ (a : A) : ρ (algebraMap A _ a) = algebraMap R _ (f a) :=
    IsLocalization.Away.map_eq f s _ _ a
  have hmem (x : Localization.Away s) : x ∈ chart T s ↔ ρ x ∈ chart T' (f s) := by
    constructor
    · intro hx
      induction hx using Algebra.adjoin_induction with
      | mem x h =>
        obtain ⟨t,rfl⟩ := h
        rw [show ρ (divBy (t:A) s) = _ from chart_fraction f s t]
        exact Algebra.subset_adjoin (Set.mem_range.mpr
          ⟨⟨f t, Finset.mem_image_of_mem _ t.property⟩,rfl⟩)
      | algebraMap a => rw [hρ]; exact (chart T' (f s)).algebraMap_mem _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
    · have lift (y : Localization.Away (f s)) (hy : y ∈ chart T' (f s)) :
          ∃ z ∈ chart T s, ρ z = y := by
        induction hy using Algebra.adjoin_induction with
        | mem y h =>
          obtain ⟨⟨b,hb⟩,rfl⟩ := h
          obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
          exact ⟨divBy a s, Algebra.subset_adjoin (Set.mem_range.mpr ⟨⟨a,ha⟩,rfl⟩),
            chart_fraction f s a⟩
        | algebraMap r =>
          obtain ⟨a,rfl⟩ := hf r
          exact ⟨_,(chart T s).algebraMap_mem a,hρ a⟩
        | add a b _ _ ha hb =>
          obtain ⟨u,hu,rfl⟩ := ha
          obtain ⟨v,hv,rfl⟩ := hb
          exact ⟨_,add_mem hu hv,map_add ρ _ _⟩
        | mul a b _ _ ha hb =>
          obtain ⟨u,hu,rfl⟩ := ha
          obtain ⟨v,hv,rfl⟩ := hb
          exact ⟨_,mul_mem hu hv,map_mul ρ _ _⟩
      intro hx
      obtain ⟨z,hz,he⟩ := lift _ hx
      have hd := chart_kernel f hk T s (x-z) ((map_sub ρ _ _).trans (sub_eq_zero.mpr he.symm))
      simpa only [sub_add_cancel] using add_mem hd hz
  obtain ⟨n,hn⟩ := hb T'
  refine ⟨n, ?_⟩
  rintro z ⟨d,hd⟩
  rw [hmem, map_mul, map_pow, hρ]
  apply hn
  refine ⟨d, fun m => ?_⟩
  simpa only [map_mul, map_pow, hρ] using (hmem _).mp (hd m)

end ScottishNine
