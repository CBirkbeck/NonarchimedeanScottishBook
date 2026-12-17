module
public import LocalPerfectoid.Questions.Q09.SplitVariable

/-! # Strict principal quotients commute with adjoining a finite set of variables -/

@[expose] public section
noncomputable section
namespace ScottishNine.Analytic
open TauCeti TauCeti.Huber Topology Filter Laurent
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsTateRing A] {n : ℕ}

theorem entry_mul_K (a : A) (x : Series n A) (j : Fin n →₀ ℕ) :
    entry (K n a * x) j = a * entry x j := by
  simp only [entry, K, Subring.coe_mul, coe_weightedC, MvPowerSeries.coeff_C_mul]

theorem scalar_injective {a : A} (ha : Function.Injective (fun x ↦ a * x)) :
    Function.Injective (fun x : Series n A ↦ K n a * x) := by
  intro x y h
  apply Laurent.ext
  intro i
  exact ha (by simpa only [entry_mul_K] using congrArg (fun z ↦ entry z i) h)

theorem scalar_dvd {a : A} (ha : IsClosedEmbedding (fun x ↦ a * x))
    {x : Series n A} (h : res n (QuotientRing.isOpenQuotientMap_mk (Ideal.span {a})).continuous x =
      0) :
    K n a ∣ x := by
  have he (i : Fin n →₀ ℕ) : a ∣ entry x i := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← entry_res (QuotientRing.isOpenQuotientMap_mk (Ideal.span {a})).continuous, h]
    simp [entry]
  choose y hy using he
  have ht : Tendsto y cofinite (𝓝 0) := by
    apply ha.isEmbedding.tendsto_nhds_iff.mpr
    simp only [Function.comp_def, mul_zero, ← hy]
    exact null x
  exact ⟨ofCoeff y ht, Laurent.ext fun i ↦ by rw [entry_mul_K, entry_ofCoeff, hy]⟩

theorem res_quot (n : ℕ) (a : A) :
    IsOpenQuotientMap
      (res n (f := Laurent.π a) (QuotientRing.isOpenQuotientMap_mk _).continuous) :=
  (QuotientRing.isOpenQuotientMap_mk _).weightedMap isWeightFamily_one_weight
    isWeightFamily_one_weight (fun _ ↦ by simp)

end ScottishNine.Analytic
end
