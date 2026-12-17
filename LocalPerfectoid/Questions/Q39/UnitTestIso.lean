module
public import LocalPerfectoid.Questions.Q39.PlusCriterion

/-! # Transport of the abstract ring test

The array conditions are functorial for homomorphisms of ring inclusions.
Transporting both input and output along an isomorphism gives invariance
without any assumptions on the topology or coherence of the rings.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Change

variable {B C α β : Type} [CommRing B] [CommRing C]
    {R : Subring B} {S : Subring C} {k m : ℕ}

section Map

variable (σ : B →+* C)

theorem map_alternates {x : Cochains B α k} (hx : Alternates x) :
    Alternates (σ ∘ x) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    cases k with
    | zero => trivial
    | succ k =>
      rw [Alternates] at hx ⊢
      refine ⟨fun a ↦ ih (hx.1 a), fun a ↦ ?_, fun a b ↦ ?_⟩
      · change σ ∘ insertFirst a (insertFirst a x) = _
        rw [hx.2.1]
        funext t
        exact map_zero σ
      · change σ ∘ insertFirst b (insertFirst a x) = _
        rw [hx.2.2]
        funext t
        exact map_neg σ _

theorem map_differential (f : α → B) (m : ℕ) (x : Cochains B α k) :
    σ ∘ differential (fun a ↦ f a ^ m) k x =
      differential (fun a ↦ (σ ∘ f) a ^ m) k (σ ∘ x) := by
  funext t
  simp only [differential_apply, Function.comp_apply, map_sum, map_mul, map_pow, map_neg, map_one]

theorem map_combine (f : α → B) (g : β → B) :
    σ ∘ combine f g = combine (σ ∘ f) (σ ∘ g) := by
  funext t
  exact map_mul σ _ _

theorem map_productPull (f : α → B) (g : β → B) (m r : ℕ) (w : B) (x : Cochains B α k) :
    σ ∘ (w • productPull f g m r k x) =
      σ w • productPull (σ ∘ f) (σ ∘ g) m r k (σ ∘ x) := by
  funext t
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, productPull, pull_apply,
    map_mul, map_prod, map_pow]

variable [Fintype α]

theorem map_ideal_top {f : α → B} (hf : ideal f = ⊤) : ideal (σ ∘ f) = ⊤ := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp ((Ideal.eq_top_iff_one _).mp hf)
  apply (Ideal.eq_top_iff_one _).mpr
  refine Ideal.mem_span_range_iff_exists_fun.mpr ⟨σ ∘ c, ?_⟩
  simpa only [Function.comp_apply, map_sum, map_mul, map_one] using congrArg σ hc

theorem map_span_pow (hσ : ∀ a ∈ R, σ a ∈ S) {f : α → B} {x : B}
    (hx : x ∈ (span R f) ^ m) : σ x ∈ (span S (σ ∘ f)) ^ m := by
  classical
  rw [← span_words'] at hx ⊢
  rw [Submodule.mem_span_range_iff_exists_fun] at hx ⊢
  obtain ⟨c, rfl⟩ := hx
  refine ⟨fun t ↦ ⟨_, hσ _ (c t).property⟩, ?_⟩
  simp only [Subring.smul_def, smul_eq_mul, words, map_sum, map_mul,
    map_prod, Function.comp_apply]

theorem Layer.map (hσ : ∀ a ∈ R, σ a ∈ S) {f : α → B} {x : Cochains B α k}
    (hx : Layer R f m x) : Layer S (σ ∘ f) m (σ ∘ x) :=
  ⟨map_alternates σ hx.1, fun t ↦ map_span_pow σ hσ (hx.2 t)⟩

end Map

/-- Transport the input backward and the output forward, keeping all
arities, exponents and refinement index sets. -/
theorem Test.iso (e : B ≃+* C) (he : ∀ a ∈ R, e a ∈ S) (hi : ∀ a ∈ S, e.symm a ∈ R)
    {w : B} {j : ℕ} (ht : Test R w j) : Test S (e w) j := by
  intro α _ _ f hf htop i m hm x hx hd
  have hd' : differential (fun a ↦ (e.symm.toRingHom ∘ f) a ^ m) _ (e.symm.toRingHom ∘ x) = 0 := by
    rw [← map_differential, hd]
    funext t
    exact map_zero e.symm.toRingHom
  obtain ⟨β, hβ, hn, g, hg, hg', r, hr, y, hy, hy'⟩ :=
    ht (e.symm.toRingHom ∘ f) (fun a ↦ hi _ (hf a)) (map_ideal_top e.symm.toRingHom htop) i m hm _
      (hx.map e.symm.toRingHom hi) hd'
  have ef : e.toRingHom ∘ (e.symm.toRingHom ∘ f) = f :=
    funext fun a ↦ e.apply_symm_apply (f a)
  have ex : e.toRingHom ∘ (e.symm.toRingHom ∘ x) = x :=
    funext fun t ↦ e.apply_symm_apply (x t)
  refine ⟨β, hβ, hn, e.toRingHom ∘ g, fun a ↦ he _ (hg a), map_ideal_top e.toRingHom hg',
    r, hr, e.toRingHom ∘ y, ?_, ?_⟩
  · have h := hy.map e.toRingHom he
    rwa [map_combine, ef] at h
  · have h := congrArg (e.toRingHom ∘ ·) hy'
    rw [map_differential, map_combine, map_productPull, ef, ex] at h
    exact h

theorem unitTest_iso (e : B ≃+* C) (R : Subring B) (j : ℕ) :
    UnitTest R j ↔ UnitTest (R.map e.toRingHom) j := by
  have he : ∀ a ∈ R, e a ∈ R.map e.toRingHom := fun a ha ↦ ⟨a, ha, rfl⟩
  have hi : ∀ a ∈ R.map e.toRingHom, e.symm a ∈ R := by
    rintro _ ⟨a, ha, rfl⟩
    exact (e.symm_apply_apply a).symm ▸ ha
  constructor
  · rintro ⟨w, hw, ht⟩
    exact ⟨⟨_, he _ w.property⟩, hw.map e.toRingHom, ht.iso e he hi⟩
  · rintro ⟨w, hw, ht⟩
    exact ⟨⟨_, hi _ w.property⟩, hw.map e.symm.toRingHom, ht.iso e.symm hi he⟩

end ScottishThirtyNine.Charts.Change
end
