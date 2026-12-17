module
public import LocalPerfectoid.Questions.Q20.PowerClosure
import TauCeti.RingTheory.AdicCompletion.Finite
import Mathlib.RingTheory.Finiteness.Cardinality

/-! # Multiplying elements of the adic closure of a finitely generated ideal -/

@[expose] public section
namespace ScottishTwenty.Content

variable {S : Type} [CommRing S] (I : Ideal S)

/-- The closure of the image of a linear functional on a precomplete
module has square contained in the image. The point is that each
increment of a sequence approximating the second factor lifts to an
equally small increment after multiplication by the first factor. -/
theorem product_closure [IsHausdorff I S] {M : Type} [AddCommGroup M] [Module S M]
    [IsPrecomplete I M] (l : M →ₗ[S] S) {x y : S}
    (hx : ∀ n : ℕ, ∃ a, x - l a ∈ I ^ n) (hy : ∀ n : ℕ, ∃ b, y - l b ∈ I ^ n) :
    ∃ z : M, l z = x * y := by
  choose a ha using hx
  choose b hb using hy
  let u (n : ℕ) := b (n + 1) - b n
  let v (n : ℕ) := (x - l (a n)) • u n + l (u n) • a n
  have hu (n : ℕ) : l (u n) ∈ I ^ n := by
    unfold u
    rw [map_sub]
    simpa only [sub_sub_sub_cancel_left] using (I ^ n).sub_mem (hb n)
      ((Ideal.pow_le_pow_right (Nat.le_succ _)) (hb (n + 1)))
  have hv (n : ℕ) : v n ∈ I ^ n • (⊤ : Submodule S M) :=
    Submodule.add_mem _ (Submodule.smul_mem_smul (ha n) Submodule.mem_top)
      (Submodule.smul_mem_smul (hu n) Submodule.mem_top)
  let z (n : ℕ) := x • b 0 + ∑ i ∈ Finset.range n, v i
  have hstep (n : ℕ) : z (n + 1) = z n + v n := by unfold z; rw [Finset.sum_range_succ, add_assoc]
  have he (n : ℕ) : l (z n) = x * l (b n) := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      rw [hstep, map_add, ih]
      unfold v u
      rw [map_add, map_smul, map_smul, map_sub, smul_eq_mul, smul_eq_mul]
      ring
  have hc {m n : ℕ} (hmn : m ≤ n) : z m ≡ z n [SMOD (I ^ m • ⊤ : Submodule S M)] := by
    induction n, hmn using Nat.le_induction with
    | base => exact SModEq.rfl
    | succ n h ih =>
      apply ih.trans
      rw [SModEq.sub_mem, hstep, sub_add_cancel_left]
      exact Submodule.neg_mem _ (Submodule.smul_mono_left (Ideal.pow_le_pow_right h) (hv n))
  obtain ⟨w, hw⟩ := IsPrecomplete.prec' (I := I) z hc
  refine ⟨w, Eq.symm ((IsHausdorff.eq_iff_smodEq (I := I)).mpr ?_)⟩
  intro n
  have h₁ : l (z n - w) ∈ I ^ n := by
    have hz := (SModEq.sub_mem.mp (hw n))
    refine Submodule.smul_induction_on (p := fun t ↦ l t ∈ I ^ n) hz ?_ ?_
    · intro r hr t _; rw [map_smul, smul_eq_mul]; exact (I ^ n).mul_mem_right _ hr
    · intro _ _ h₁ h₂; rw [map_add]; exact (I ^ n).add_mem h₁ h₂
  rw [map_sub, he] at h₁
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← sub_add_sub_cancel (x * y) (x * l (b n)),
    ← mul_sub]
  exact (I ^ n).add_mem ((I ^ n).mul_mem_left _ (hb n)) h₁

/-- No noetherian or weak proregularity hypothesis is needed. -/
theorem ideal_product_closure [IsAdicComplete I S] (J : Ideal S) (hj : J.FG)
    {x y : S} (hx : ∀ n : ℕ, ∃ a ∈ J, x - a ∈ I ^ n) (hy : ∀ n : ℕ, ∃ b ∈ J, y - b ∈ I ^ n) :
    x * y ∈ J := by
  have : Module.Finite S J := Module.Finite.iff_fg.mpr hj
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' S J
  have := IsAdicComplete.of_finite_projective I (Fin m → S)
  have hp (w : S) (h : ∀ n : ℕ, ∃ a ∈ J, w - a ∈ I ^ n) (n : ℕ) :
      ∃ a, w - J.subtype.comp f a ∈ I ^ n := by
    obtain ⟨a, ha, ha'⟩ := h n
    obtain ⟨t, ht⟩ := hf ⟨a, ha⟩
    exact ⟨t, by rw [LinearMap.comp_apply, ht]; exact ha'⟩
  obtain ⟨z, hz⟩ := product_closure I (J.subtype.comp f) (hp x hx) (hp y hy)
  rw [← hz]
  exact (f z).property

/-- The square of the adic closure of a finitely generated ideal
is contained in the original ideal. -/
theorem closure_sq [IsAdicComplete I S] (J : Ideal S) (hj : J.FG) :
    (⨅ n : ℕ, J ⊔ I ^ n) ^ 2 ≤ J := by
  have h {x : S} (hx : x ∈ ⨅ n : ℕ, J ⊔ I ^ n) (n : ℕ) : ∃ a ∈ J, x - a ∈ I ^ n := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
      ((iInf_le (fun n : ℕ ↦ J ⊔ I ^ n) n) hx)
    exact ⟨a, ha, by rw [add_sub_cancel_left]; exact hb⟩
  rw [pow_two, Ideal.mul_le]
  exact fun _ hx _ hy ↦ ideal_product_closure I J hj (h hx) (h hy)

theorem radical_closure [IsAdicComplete I S] (J : Ideal S) (hj : J.FG) :
    (⨅ n : ℕ, J ⊔ I ^ n).radical = J.radical := by
  refine le_antisymm ?_ (Ideal.radical_mono (le_iInf fun _ ↦ le_sup_left))
  apply (Ideal.radical_isRadical _).radical_le_iff.mpr
  exact fun x hx ↦ ⟨2, closure_sq I J hj (Ideal.pow_mem_pow hx _)⟩

end ScottishTwenty.Content
