module

public import LocalPerfectoid.Questions.Q05.FiveControlled
import Mathlib.Tactic.Ring

@[expose] public section
namespace ScottishFive

open scoped nonZeroDivisors
open ScottishNine TauCeti.Localization
noncomputable section

variable {W C D : Type*} [CommRing W] [CommRing C] [CommRing D]

theorem Controlled.of_bijective {p : ℕ} (h : Controlled p D)
    (f : W →+* D) (hf : Function.Bijective f) : Controlled p W := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, fun k x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := hM _ _ (hx.map f)
  obtain ⟨z, rfl⟩ := hf.2 y
  exact ⟨z, hf.1 (by simp only [map_mul, map_pow, map_natCast, hy])⟩

/-- Coordinate description of an integral chart. -/
structure SplitData (θ : W →+* C) (φ : ℕ → W →+* D) (σ : C →+* D) (g : ℕ → D) : Prop where
  joint : ∀ x, θ x = 0 → (∀ i, φ i x = 0) → x = 0
  supported : ∀ x, (θ x, fun i ↦ φ i x) ∈ branches σ g
  diagonal : ∀ a, ∃ x, θ x = a ∧ ∀ i, φ i x = σ a
  spike : ∀ i, ∃ x, θ x = 0 ∧ ∀ j, φ j x = if i = j then g j else 0
  center_surj : Function.Surjective σ

theorem SplitData.controlled {θ : W →+* C} {φ : ℕ → W →+* D}
    {σ : C →+* D} {g : ℕ → D} (h : SplitData θ φ σ g)
    {p : ℕ} (hb : Controlled p (branches σ g)) : Controlled p W := by
  classical
  let f : W →+* branches σ g :=
    (θ.prod (RingHom.pi φ)).codRestrict (branches σ g) h.supported
  apply hb.of_bijective f
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
    exact h.joint x (congrArg (fun z ↦ z.val.1) hx) fun i ↦ congrArg (fun z ↦ z.val.2 i) hx
  · rintro ⟨⟨a,b⟩, hm, hs⟩
    change ∀ i, g i ∣ b i - σ a at hm
    change {i | b i ≠ σ a}.Finite at hs
    choose c hc using fun i ↦ hm i
    choose d hd using fun i ↦ h.center_surj (c i)
    choose z hz hz' using h.spike
    choose w hw hw' using h.diagonal
    refine ⟨w a + ∑ i ∈ hs.toFinset, z i * w (d i), ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · change θ _ = a
      simp [hw, hz]
    · funext i
      change φ i _ = b i
      simp only [map_add, map_sum, map_mul, hw', hz', ite_mul, zero_mul, hd]
      rw [Finset.sum_ite_eq']
      split
      next hi => rw [← hc, add_sub_cancel]
      next hi =>
        rw [hs.mem_toFinset] at hi
        change ¬ b i ≠ σ a at hi
        simp [not_not.mp hi]

section Chart

variable (T : Finset W) (s : W)

def gen : W →+* chart T s := algebraMap _ _

def frac (t : W) (ht : t ∈ T) : chart T s :=
  ⟨divBy t s, Algebra.subset_adjoin ⟨⟨t, ht⟩, rfl⟩⟩

theorem gen_mul_frac (t : W) (ht : t ∈ T) : gen T s s * frac T s t ht = gen T s t :=
  Subtype.ext (algebraMap_mul_divBy t s)

theorem gen_regular {x y : chart T s} (h : gen T s s * x = gen T s s * y) : x = y :=
  Subtype.ext ((IsLocalization.Away.algebraMap_isUnit s
    (S := Localization.Away s)).mul_left_cancel (congrArg Subtype.val h))

@[elab_as_elim]
theorem chart_ind {P : chart T s → Prop}
    (base : ∀ a, P (gen T s a))
    (ratio : ∀ t ht, P (frac T s t ht))
    (add : ∀ x y, P x → P y → P (x+y))
    (mul : ∀ x y, P x → P y → P (x*y)) (z : chart T s) : P z := by
  refine Algebra.adjoin_induction (p := fun x hx ↦ P ⟨x, hx⟩) ?_ base
    (fun _ _ _ _ hx hy ↦ add _ _ hx hy) (fun _ _ _ _ hx hy ↦ mul _ _ hx hy) z.property
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  exact ratio t ht

theorem gen_torsion (x : W) : gen T s x = 0 ↔ ∃ n : ℕ, s ^ n * x = 0 := by
  change (⟨algebraMap W (Localization.Away s) x, _⟩ : chart T s) = 0 ↔ _
  rw [Subtype.ext_iff]
  change algebraMap W (Localization.Away s) x = 0 ↔ _
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers s)]
  constructor
  · rintro ⟨⟨_, n, rfl⟩, h⟩
    exact ⟨n, h⟩
  · rintro ⟨n, h⟩
    exact ⟨Submonoid.pow s n, h⟩

theorem gen_surj (z : chart T s) :
    ∃ n : ℕ, ∃ x : W, z * gen T s s ^ n = gen T s x := by
  obtain ⟨n, x, h⟩ := IsLocalization.Away.surj s z.val
  exact ⟨n, x, Subtype.ext h⟩

variable {T s} {U : Finset C} {r : C} (f : W →+* C) (hs : f s = r)
  (ht : ∀ t ∈ T, f t ∈ U)

def cmap (hs : f s = r) (ht : ∀ t ∈ T, f t ∈ U) : chart T s →+* chart U r := by
  let g := (algebraMap C (Localization.Away r)).comp f
  have hu : IsUnit (g s) := by
    rw [RingHom.comp_apply, hs]
    exact IsLocalization.Away.algebraMap_isUnit r
  let F : chart T s →+* Localization.Away r :=
    (IsLocalization.Away.lift (S := Localization.Away s) s hu).comp (chart T s).val.toRingHom
  have he (x : W) : F (gen T s x) = g x := IsLocalization.Away.lift_eq (S := Localization.Away s) s hu x
  refine F.codRestrict (chart U r) ?_
  intro z
  induction z using chart_ind with
  | base x => rw [he]; exact (chart U r).algebraMap_mem (f x)
  | ratio t h =>
    have eq : F (frac T s t h) = divBy (f t) r := by
      apply hu.mul_left_cancel
      rw [← he s, ← map_mul, gen_mul_frac, he, he]
      dsimp only [g, RingHom.comp_apply]
      rw [hs, algebraMap_mul_divBy]
    rw [eq]
    exact (frac U r _ (ht t h)).property
  | add x y hx hy => rw [map_add]; exact (chart U r).add_mem hx hy
  | mul x y hx hy => rw [map_mul]; exact (chart U r).mul_mem hx hy

@[simp] theorem cmap_gen (x : W) : cmap f hs ht (gen T s x) = gen U r (f x) := by
  apply Subtype.ext
  exact IsLocalization.Away.lift_eq (S := Localization.Away s) s
    (g := (algebraMap C (Localization.Away r)).comp f)
    (by rw [RingHom.comp_apply, hs]; exact IsLocalization.Away.algebraMap_isUnit r) x

@[simp] theorem cmap_frac (t : W) (h : t ∈ T) :
    cmap f hs ht (frac T s t h) = frac U r (f t) (ht t h) := by
  apply gen_regular
  rw [gen_mul_frac]
  have h' := congrArg (cmap f hs ht) (gen_mul_frac T s t h)
  rw [map_mul, cmap_gen, cmap_gen, hs] at h'
  exact h'

end Chart

end
end ScottishFive
