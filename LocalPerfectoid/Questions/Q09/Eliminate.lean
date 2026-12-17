module
public import LocalPerfectoid.Questions.Q09.ScalarQuotient

/-! # Elimination of any chosen graph variable -/

@[expose] public section
noncomputable section
namespace ScottishNine.Analytic
open TauCeti TauCeti.Huber Topology Filter Laurent Branch
variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A] {n : ℕ}

set_option maxHeartbeats 1000000 in
theorem eliminate {R : Type} [CommRing R] (φ : R →+* A) (g : R) (f : Fin (n+1) → R)
    (i : Fin (n+1))
    (h : IsClosedEmbedding (fun x => equation φ g (f i) * x)) :
    let d := equations (φ g) (φ ∘ f)
    let a := equation φ g (f i)
    let ψ := nextMap φ g (f i)
    Function.Injective (fun x => d i * x) ∧
    ∃ u : Series (n+1) A →+* Series n (Mod a), IsOpenQuotientMap u ∧
      RingHom.ker u = Ideal.span {d i} ∧
      ∀ j, u (d (i.succAbove j)) = equations (ψ g) (ψ ∘ f ∘ i.succAbove) j := by
  intro d a ψ
  obtain ⟨e,he,he',hc,hx,hx'⟩ := split_variable (A := A) i
  have ei : e (d i) = K n a := by
    change e (K _ (φ g) * X i - K _ (φ (f i))) = K n (K 1 (φ g) * X 0 - K 1 (φ (f i)))
    rw [map_sub, map_mul, hc, hx, hc, map_sub, map_mul]
  have inj : Function.Injective (fun x => d i * x) := by
    intro x y hxy
    have hw := congrArg e hxy
    simp only [map_mul, ei] at hw
    exact e.injective (scalar_injective (n := n) h.injective hw)
  let π := Laurent.π a
  have hp : Continuous π := (QuotientRing.isOpenQuotientMap_mk _).continuous
  let u := (res n hp).comp e.toRingHom
  have ho : IsOpenQuotientMap e := (show Series (n+1) A ≃ₜ Series n (Series 1 A) from
    ⟨e.toEquiv,he,he'⟩).isOpenQuotientMap
  refine ⟨inj, u, (res_quot n a).comp ho, ?_, ?_⟩
  · apply le_antisymm
    · intro x hx
      change res n hp (e x) = 0 at hx
      obtain ⟨y,hy⟩ := scalar_dvd h hx
      apply Ideal.mem_span_singleton.mpr
      refine ⟨e.symm y,e.injective ?_⟩
      rw [hy,map_mul,ei,e.apply_symm_apply]
    · refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      change res n hp (e (d i)) = 0
      rw [ei]
      have ha : π a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      simp [res,K,ha]
  intro j
  change res n hp (e (K _ (φ g) * X (i.succAbove j) - K _ (φ (f (i.succAbove j))))) = _
  rw [map_sub, map_mul, hc, hx', hc]
  simp [res, equations, K, X, ψ, nextMap, c, π, a]

end ScottishNine.Analytic
end
