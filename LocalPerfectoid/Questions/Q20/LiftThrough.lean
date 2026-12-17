module
public import LocalPerfectoid.Questions.Q20.TransferSquare
public import LocalPerfectoid.Questions.Q20.Interpolate

/-! # Passing a trace identity to the completion before taking a quotient -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function Filter Topology TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace
open scoped Uniformity

variable {D B S : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [CompleteSpace D] [T2Space D]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    [CommRing S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]

/-- Extend into the complete Hausdorff algebra D. The final target B
can be non-Hausdorff, so multiplicativity must be checked in D first. -/
theorem interpolate_through (q : D →+* B) (hq : IsOpenQuotientMap q)
    (j : D →+* S) (hj : Continuous j)
    (L : S →+ D) (hL : Continuous L)
    (h₁ : q (L 1) = 1) (hr : ∀ d, L (j d) = d * L 1)
    (hm : ∀ x y, L x * L y = L 1 * L (x * y)) :
    ∃ g : Completion S →+* B, IsOpenQuotientMap g ∧ Interpolated q g := by
  let T : Completion S → D := Completion.extension L
  have hc : Continuous T := Completion.continuous_extension
  have ht (x : S) : T ↑x = L x :=
    Completion.extension_coe (uniformContinuous_of_continuousAt_zero L hL.continuousAt) x
  have ha (x y : Completion S) : T (x + y) = T x + T y := by
    refine Completion.induction_on₂ x y
      (isClosed_eq (hc.comp (continuous_fst.add continuous_snd))
        ((hc.comp continuous_fst).add (hc.comp continuous_snd))) ?_
    intro a b
    rw [← Completion.coe_add, ht, ht, ht, map_add]
  have hp (x y : Completion S) : T x * T y = L 1 * T (x * y) := by
    refine Completion.induction_on₂ x y
      (isClosed_eq ((hc.comp continuous_fst).mul (hc.comp continuous_snd))
        (continuous_const.mul (hc.comp (continuous_fst.mul continuous_snd)))) ?_
    intro a b
    rw [← Completion.coe_mul, ht, ht, ht, hm]
  let g : Completion S →+* B :=
    { toFun := fun x ↦ q (T x)
      map_zero' := by rw [← Completion.coe_zero, ht, map_zero, map_zero]
      map_one' := by rw [← Completion.coe_one, ht, h₁]
      map_add' := fun x y ↦ by rw [ha, map_add]
      map_mul' := fun x y ↦ by rw [← map_mul q, hp, map_mul, h₁, one_mul] }
  let i := (Completion.coeRingHom : S →+* Completion S).comp j
  have hi : Continuous i := (Completion.continuous_coe S).comp hj
  have hg (d : D) : g (i d) = q d := by
    change q (T (↑(j d) : Completion S)) = _
    rw [ht, hr, map_mul, h₁, mul_one]
  have hint : Interpolated q g := by
    let t : Completion S →+ D :=
      { toFun := T
        map_zero' := by rw [← Completion.coe_zero, ht, map_zero]
        map_add' := ha }
    refine ⟨L 1, i, t, hc, h₁, fun _ ↦ rfl, ?_, hp⟩
    intro d
    exact (ht (j d)).trans (hr d)
  refine ⟨g, ⟨?_, hq.continuous.comp hc, ?_⟩, hint⟩
  · intro b
    obtain ⟨d, rfl⟩ := hq.surjective b
    exact ⟨i d, hg d⟩
  · apply IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr
    have ho := IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mp hq.isOpenMap
    have he : (g : Completion S → B) ∘ i = q := funext hg
    rw [← he, ← Filter.map_map] at ho
    exact ho.trans (Filter.map_mono (show Filter.map i (𝓝 0) ≤ 𝓝 0 from
      (map_zero i) ▸ hi.tendsto 0))

theorem lift_through (q : D →+* B) (hq : IsOpenQuotientMap q)
    (j : D →+* S) (hj : Continuous j)
    (L : S →+ D) (hL : Continuous L)
    (h₁ : q (L 1) = 1) (hr : ∀ d, L (j d) = d * L 1)
    (hm : ∀ x y, L x * L y = L 1 * L (x * y)) :
    ∃ g : Completion S →+* B, IsOpenQuotientMap g := by
  obtain ⟨g, hg, _⟩ := interpolate_through q hq j hj L hL h₁ hr hm
  exact ⟨g, hg⟩

end ScottishTwenty.Ordinary
end
