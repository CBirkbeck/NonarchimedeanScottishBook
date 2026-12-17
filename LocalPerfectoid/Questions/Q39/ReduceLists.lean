module
public import LocalPerfectoid.Questions.Q39.LiftCycle

/-! # Lifting denominators and boundaries across nilpotent reduction -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Reduction
open TauCeti TauCeti.Huber

variable {B C α β : Type} [CommRing B] [CommRing C] {R : Subring B} {S : Subring C}
    {k : ℕ}

theorem carry_diff (φ : B →+* C) (g : α → B) (x : Cochains B α k) :
    φ ∘ differential g _ x = differential (φ ∘ g) _ (φ ∘ x) := by
  simpa only [pow_one] using Change.map_differential φ g 1 x

variable (π : B →+* C) (hp : Function.Surjective π)
    (hn : ∀ a, π a = 0 → IsNilpotent a) (φ : R →+* S)
    (hφ : ∀ a : R, (φ a : C) = π a)

include hp hn in
theorem top_of_map [Fintype α] {g : α → B} (hg : ideal (π ∘ g) = ⊤) :
    ideal g = ⊤ := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp ((Ideal.eq_top_iff_one _).mp hg)
  choose a ha using fun i ↦ hp (c i)
  let b := ∑ i, a i * g i
  have he : π b = 1 := by simpa only [b, map_sum, map_mul, ha, Function.comp_apply] using hc
  have hu := (hn (1 - b) (by rw [map_sub, map_one, he, sub_self])).isUnit_one_sub
  rw [sub_sub_cancel] at hu
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_range_iff_exists_fun.mpr ⟨a, rfl⟩) hu

include hp hn hφ in
theorem unit_list_iff [Fintype α] (g : α → R) :
    ideal (S.subtype ∘ (φ ∘ g)) = ⊤ ↔ ideal (R.subtype ∘ g) = ⊤ := by
  have he : S.subtype ∘ (φ ∘ g) = π ∘ (R.subtype ∘ g) := funext fun i ↦ hφ (g i)
  rw [he]
  exact ⟨top_of_map π hp hn, Change.map_ideal_top π⟩

include hφ in
theorem div_kernel (hk : ∀ b, π b = 0 → b ∈ R) {d : R} (hd : IsUnit (d : B))
    (a : R) (ha : φ a = 0) (n : ℕ) : d ^ n ∣ a := by
  have he : π a = 0 := by rw [← hφ, ha]; rfl
  let b : B := ((hd.pow n).unit⁻¹ : Bˣ).val
  have hb : (d : B) ^ n * b = 1 := (hd.pow n).mul_val_inv
  refine ⟨⟨b * a, hk _ (by rw [map_mul, he, mul_zero])⟩, Subtype.ext ?_⟩
  rw [Subring.coe_mul, Subring.coe_pow]
  change (a : B) = (d : B) ^ n * (b * a)
  rw [← mul_assoc, hb, one_mul]

theorem left_regular {a : R} (ha : IsUnit (a : B)) : IsLeftRegular a :=
  fun _ _ h ↦ Subtype.ext (ha.mul_left_cancel (congrArg R.subtype h))

include hp hn in
theorem unit_of_map {a : B} (ha : IsUnit (π a)) : IsUnit a := by
  obtain ⟨b, hb⟩ := hp ((ha.unit⁻¹ : Cˣ) : C)
  have hu := (hn (1 - a * b)
    (by rw [map_sub, map_one, map_mul, hb, ha.mul_val_inv, sub_self])).isUnit_one_sub
  rw [sub_sub_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

variable [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]

theorem inside [Fintype α] (ho : IsOpen (R : Set B)) {g : α → R}
    (hg : ideal (R.subtype ∘ g) = ⊤) : ∃ d ∈ ideal g, IsUnit (d : B) := by
  obtain ⟨t, ht⟩ := Change.exists_pseudo ho
  obtain ⟨n, hn⟩ := (Change.adm_iff ho ht g).mpr hg
  exact ⟨_, hn, by rw [Subring.coe_pow]; exact ht.isUnit.pow _⟩

include hφ in
/-- Any primitive modulo the kernel can be corrected without changing
the denominator or the auxiliary list. -/
theorem correct [Fintype α] (ho : IsOpen (R : Set B)) (hk : ∀ b, π b = 0 → b ∈ R)
    {g : α → R} (hg : ideal (R.subtype ∘ g) = ⊤)
    (x : cycles g 1 (k + 1)) (y : Cochains R α k) (hy : Entries g y)
    (he : ∀ t, φ (x.val t) = φ (differential g _ y t)) :
    ∃ z : Cochains R α k, Entries g z ∧ differential g _ z = x.val := by
  obtain ⟨d, hd, hu⟩ := inside ho hg
  have h : IsUnit ((φ d : S) : C) := by rw [hφ]; exact hu.map π
  have hx : differential g _ x.val = 0 := by
    simpa only [pow_one] using LinearMap.mem_ker.mp x.property.2
  obtain ⟨v, hv, hv', _⟩ := kernel_primitive φ (left_regular hu) (left_regular h)
    (div_kernel π φ hφ hk hu) g hd (x.val - differential g _ y)
    (x.property.1.1.sub (hy.1.diff g)) (by rw [map_sub, hx, differential_squared, sub_zero])
    (by funext t; rw [Function.comp_apply, Pi.sub_apply, map_sub, he, sub_self]; rfl)
  refine ⟨v + y, (entries_iff _ _).mp
    (Submodule.add_mem _ ((entries_iff _ _).mpr hv) ((entries_iff _ _).mpr hy)), ?_⟩
  rw [map_add, hv', sub_add_cancel]

end ScottishThirtyNine.Charts.Reduction
end
