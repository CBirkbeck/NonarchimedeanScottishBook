module

public import LocalPerfectoid.Questions.Q05.FiveSplitting

@[expose] public section
namespace ScottishFive

open scoped nonZeroDivisors
open ScottishNine TauCeti.Localization
noncomputable section
variable {W C D : Type*} [CommRing W] [CommRing C] [CommRing D]
variable {θ : W →+* C} {φ : ℕ → W →+* D} {σ : C →+* D} {g : ℕ → D}

theorem chart_surjective [DecidableEq D] (hs : Function.Surjective σ)
    (U : Finset C) (r : C) :
    Function.Surjective (cmap σ (s := r) rfl
      (fun x hx ↦ Finset.mem_image_of_mem σ (show x ∈ U from hx))) := by
  intro y
  induction y using chart_ind with
  | base x =>
    obtain ⟨a, rfl⟩ := hs x
    exact ⟨gen U r a, cmap_gen ..⟩
  | ratio t h =>
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    exact ⟨frac U r a ha, cmap_frac ..⟩
  | add _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a+b, map_add _ _ _⟩
  | mul _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a*b, map_mul _ _ _⟩

section

variable [DecidableEq C] [DecidableEq D]
  (T : Finset W) (s : W)
  (hs : ∀ i, φ i s = σ (θ s))
  (ht : ∀ t ∈ T, ∀ i, φ i t = σ (θ t))

def cHead (θ : W →+* C) : chart T s →+* chart (T.image θ) (θ s) :=
  cmap θ rfl (fun _ h ↦ Finset.mem_image_of_mem θ h)

def cCenter (θ : W →+* C) (σ : C →+* D) :
    chart (T.image θ) (θ s) →+* chart ((T.image θ).image σ) (σ (θ s)) :=
  cmap σ rfl (fun _ h ↦ Finset.mem_image_of_mem σ h)

def cBranch (hs : ∀ i, φ i s = σ (θ s)) (ht : ∀ t ∈ T, ∀ i, φ i t = σ (θ t)) (i : ℕ) :
    chart T s →+* chart ((T.image θ).image σ) (σ (θ s)) :=
  cmap (φ i) (hs i) (fun t h ↦ by
    rw [ht t h i]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ h))

def cg (θ : W →+* C) (σ : C →+* D) (g : ℕ → D) (i : ℕ) :
    chart ((T.image θ).image σ) (σ (θ s)) :=
  gen _ _ (g i)

theorem SplitData.chart_supported (h : SplitData θ φ σ g) (x : chart T s) :
    (cHead T s θ x, fun i ↦ cBranch T s hs ht i x) ∈
      branches (cCenter T s θ σ) (cg T s θ σ g) := by
  induction x using chart_ind with
  | base a =>
    have h' := h.supported a
    constructor
    · intro i
      change cg T s θ σ g i ∣ cBranch T s hs ht i (gen T s a) -
        cCenter T s θ σ (cHead T s θ (gen T s a))
      simp only [cg, cBranch, cCenter, cHead, cmap_gen, ← map_sub]
      exact map_dvd _ (h'.1 i)
    · refine h'.2.subset fun i hi ↦ ?_
      change φ i a ≠ σ (θ a)
      intro he
      apply hi
      simp only [cBranch, cCenter, cHead, cmap_gen, he]
  | ratio t hm =>
    have he (i : ℕ) : cBranch T s hs ht i (frac T s t hm) =
        cCenter T s θ σ (cHead T s θ (frac T s t hm)) := by
      simp only [cHead, cBranch, cCenter, cmap_frac, ht t hm]
    constructor
    · intro i
      simp only [he, sub_self, dvd_zero]
    · simp [he]
  | add x y hx hy =>
    exact (show _ ∈ branches _ _ from by
      simpa only [map_add, Prod.mk_add_mk, Pi.add_def] using
        (branches (cCenter T s θ σ) (cg T s θ σ g)).add_mem hx hy)
  | mul x y hx hy =>
    exact (show _ ∈ branches _ _ from by
      simpa only [map_mul, Prod.mk_mul_mk, Pi.mul_def] using
        (branches (cCenter T s θ σ) (cg T s θ σ g)).mul_mem hx hy)

theorem SplitData.chart_diagonal (h : SplitData θ φ σ g) (y : chart (T.image θ) (θ s)) :
    ∃ x : chart T s, cHead T s θ x = y ∧
      ∀ i, cBranch T s hs ht i x = cCenter T s θ σ y := by
  induction y using chart_ind with
  | base a =>
    obtain ⟨x, h₁, h₂⟩ := h.diagonal a
    exact ⟨gen T s x, by simp [cHead, h₁], fun i ↦ by simp [cBranch, cCenter, h₂]⟩
  | ratio u hm =>
    obtain ⟨t, hu, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨frac T s t hu, by simp [cHead], fun i ↦ by simp [cBranch, cCenter, ht t hu]⟩
  | add a b ha hb =>
    obtain ⟨x, rfl, hx⟩ := ha
    obtain ⟨y, rfl, hy⟩ := hb
    exact ⟨x+y, map_add _ _ _, fun i ↦ by rw [map_add, hx, hy, map_add]⟩
  | mul a b ha hb =>
    obtain ⟨x, rfl, hx⟩ := ha
    obtain ⟨y, rfl, hy⟩ := hb
    exact ⟨x*y, map_mul _ _ _, fun i ↦ by rw [map_mul, hx, hy, map_mul]⟩

theorem SplitData.chart_joint [IsDomain D] (h : SplitData θ φ σ g)
    (x : chart T s) (hc : cHead T s θ x = 0)
    (hd : ∀ i, cBranch T s hs ht i x = 0) : x = 0 := by
  obtain ⟨k, a, he⟩ := gen_surj T s x
  have ha := congrArg (cHead T s θ) he
  rw [map_mul, hc, zero_mul, cHead, cmap_gen] at ha
  obtain ⟨m, hm⟩ := (gen_torsion _ _ _).mp ha.symm
  have hkill : s^(m+1) * a = 0 := by
    apply h.joint
    · rw [map_mul, map_pow, pow_succ', mul_assoc, hm, mul_zero]
    · intro i
      have hi := congrArg (cBranch T s hs ht i) he
      rw [map_mul, hd, zero_mul, cBranch, cmap_gen] at hi
      obtain ⟨l, hl⟩ := (gen_torsion _ _ _).mp hi.symm
      rw [map_mul, map_pow, hs]
      rcases mul_eq_zero.mp hl with hz | hz
      · rw [eq_zero_of_pow_eq_zero hz, zero_pow (by omega), zero_mul]
      · rw [hz, mul_zero]
  have hzero : gen T s a = 0 := (gen_torsion _ _ _).mpr ⟨_, hkill⟩
  apply Subtype.ext
  apply ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s).pow k).mul_right_cancel
  rw [Subalgebra.coe_zero, zero_mul]
  exact congrArg Subtype.val (he.trans hzero)

theorem SplitData.on_chart [IsDomain D] (h : SplitData θ φ σ g) :
    SplitData (cHead T s θ) (cBranch T s hs ht) (cCenter T s θ σ) (cg T s θ σ g) where
  joint := h.chart_joint T s hs ht
  supported := h.chart_supported T s hs ht
  diagonal := h.chart_diagonal T s hs ht
  center_surj := chart_surjective h.center_surj _ _
  spike := by
    intro i
    obtain ⟨x, h₁, h₂⟩ := h.spike i
    refine ⟨gen T s x, by simp [cHead, h₁], fun j ↦ ?_⟩
    by_cases hij : i = j <;> simp [cBranch, cg, h₂, hij]

end

theorem pairwise_transfer {p : ℕ} (f : C →+* D) {a : ℕ → C}
    (h : Pairwise fun i j ↦ IsCoprime
      (Ideal.Quotient.mk (Ideal.span {(p : C)}) (a i))
      (Ideal.Quotient.mk (Ideal.span {(p : C)}) (a j))) :
    Pairwise fun i j ↦ IsCoprime
      (Ideal.Quotient.mk (Ideal.span {(p : D)}) (f (a i)))
      (Ideal.Quotient.mk (Ideal.span {(p : D)}) (f (a j))) := by
  have he : Ideal.span {(p : C)} ≤ Ideal.comap f (Ideal.span {(p : D)}) := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _
  exact fun _ _ hij ↦ (h hij).map (Ideal.quotientMap _ f he)

end
end ScottishFive
