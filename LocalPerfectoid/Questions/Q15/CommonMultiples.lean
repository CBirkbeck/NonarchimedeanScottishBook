module
public import LocalPerfectoid.Questions.Q15.IntegerValue

/-! # Countable common multiples and the norm group -/

@[expose] public section
namespace ScottishFifteen
open Function TauCeti
open scoped NormedField Valued

/-- Existence of a least common multiple for sequences with a common
nonzero multiple. There is no monotonicity requirement. -/
def CommonMultiples (V : Type) [CommRing V] : Prop :=
  ∀ a : ℕ → V, ∀ b : V, b ≠ 0 → (∀ n, a n ∣ b) →
    ∃ q : V, ∀ v : V, (∀ n, a n ∣ v) ↔ q ∣ v

theorem CommonMultiples.transfer {V W : Type} [CommRing V] [CommRing W]
    (h : CommonMultiples V) (e : V ≃+* W) : CommonMultiples W := by
  intro a b hb hd
  have h0 : e.symm b ≠ 0 := fun he ↦ hb (e.symm.injective (he.trans (map_zero _).symm))
  obtain ⟨q, hq⟩ := h (fun n ↦ e.symm (a n)) (e.symm b) h0 (fun n ↦ map_dvd e.symm (hd n))
  refine ⟨e q, fun v ↦ ⟨fun hv ↦ ?_, fun hv n ↦ ?_⟩⟩
  · simpa using map_dvd e ((hq (e.symm v)).mp (fun n ↦ map_dvd e.symm (hv n)))
  · have ha := (hq q).mpr dvd_rfl n
    exact dvd_trans (by simpa using map_dvd e ha : a n ∣ e q) hv

theorem CommonMultiples.intersections {V : Type} [CommRing V] [IsDomain V] [IsBezout V]
    (h : CommonMultiples V) : BoundedIntersections V := by
  intro L _ hg d hd hb
  by_cases ht : L 0 = ⊥
  · have he : (⨅ i, L i) = ⊥ := bot_unique ((iInf_le L 0).trans ht.le)
    rw [he]
    exact Submodule.fg_bot
  choose a ha using fun n ↦ (IsBezout.isPrincipal_of_FG _ (hg n)).principal
  have h₀ : a 0 ≠ 0 := fun hz ↦ ht (by rw [ha, hz]; simp)
  have he (i : ℕ) (v : V) : v ∈ L i ↔ a i ∣ v := by rw [ha]; exact Ideal.mem_span_singleton
  obtain ⟨q, hq⟩ := h a (d * a 0) (mul_ne_zero hd h₀) (fun n ↦
    (he _ _).mp (hb n _ ((he _ _).mpr dvd_rfl)))
  have heq : (⨅ i, L i) = Ideal.span {q} := by
    ext v
    rw [Ideal.mem_iInf, Ideal.mem_span_singleton, ← hq]
    exact forall_congr' fun i ↦ he i v
  rw [heq]
  exact Submodule.fg_span_singleton _

end ScottishFifteen
