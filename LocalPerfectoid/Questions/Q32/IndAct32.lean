module

public import LocalPerfectoid.Questions.Q32.IndAct32Shift

/-!
# Scalar translations descend to extended coefficient quotients

For each iterated rational chart, small translations of the distinguished
variable descend through the extension of any coefficient ideal. Their
differences take the image of the power-bounded subring into its multiple
by a fixed topologically nilpotent unit. The quotient need not be uniform.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.ScottishBook.Ind32

open TauCeti.Huber Taylor32 IndWeier32 Filter Topology

section Quotient

variable {S D : Type} [CommRing S] [CommRing D] [TopologicalSpace D] [IsTopologicalRing D]

private theorem descend_action (s : S →+* D) (I : Ideal S) (φ : D →+* D)
    (hc : Continuous φ) (h : ∀ x, φ (s x) = s x) :
    ∃ ψ : D ⧸ I.map s →+* D ⧸ I.map s,
      Continuous ψ ∧ ∀ x, ψ (Ideal.Quotient.mk (I.map s) x) = Ideal.Quotient.mk (I.map s) (φ x) := by
  let J := I.map s
  let q := Ideal.Quotient.mk J
  have hk : J ≤ RingHom.ker (q.comp φ) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change q (φ (s x)) = 0
    rw [h]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem s hx)
  have he (x) (hx : x ∈ J) : q.comp φ x = 0 := hk hx
  exact ⟨Ideal.Quotient.lift J (q.comp φ) he, Ideal.Quotient.continuous_lift J (f := q.comp φ)
    ((QuotientRing.isOpenQuotientMap_mk J).continuous.comp hc) he,
    fun _ => Ideal.Quotient.lift_mk J _ he⟩

end Quotient

section Scalar

variable {K σ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [Finite σ] {U D : Type}
    [CommRing U] [UniformSpace U] [IsUniformAddGroup U] [IsTopologicalRing U] [IsTateRing U]
    [CompleteSpace U] [T2Space U] [IsStablyUniform U]
    [CommRing D] [UniformSpace D] [IsTopologicalRing D] [IsTateRing D]
    {b : Disc K (Option σ) →+* U} {t : Disc K (Option σ) →+* D}

set_option maxHeartbeats 1200000 in
/-- Shift the distinguished variable by every sufficiently small scalar.
The same integral subring and the same multiplier work for all the shifts. -/
theorem quotient_action (hb : Lift K b) (ht : Desc32.Tower b t)
    (I : Ideal (Disc K σ)) (f : Polynomial (Disc K σ)) :
    let J := I.map (t.comp (algebraMap (Disc K σ) (Disc K (Option σ))))
    let E := D ⧸ J
    let g := fun a : K => Ideal.Quotient.mk J (t (f.eval₂
      (algebraMap (Disc K σ) (Disc K (Option σ))) (var K σ + algebraMap K _ a)))
    ∃ (R : Subring E) (π : Eˣ) (ε : ℝ),
      IsOpen (R : Set E) ∧ IsBounded (R : Set E) ∧ IsTopologicallyNilpotent (π : E) ∧
      0 < ε ∧ ∀ d : K, ‖d‖ < ε → ∃ φ : E →+* E, Continuous φ ∧ φ π = π ∧
        (∀ z ∈ R, ∃ y ∈ R, z - φ z = (π : E) * y) ∧
        ∀ a : K, φ (g a) = g (a + d) := by
  intro J E g
  have _ := ht.addGroup
  have _ := ht.complete
  have _ := ht.hausdorff
  have _ := ht.stable
  have _ := IsStablyUniform.isUniform (A := D)
  obtain ⟨φ, hφ, hdiff, hcoeff, hX⟩ := scalar_shifts K σ
  obtain ⟨p, ψ, hψ, he⟩ := hb.2 φ hφ hdiff
  obtain ⟨η, hη, he'⟩ := Tame.tower (σ := fun d => (φ d).toRingHom) hψ he ht
  let u := hη.1.isUnit.unit
  let q := Ideal.Quotient.mk J
  let R := (powerBoundedSubring D).map q
  let π : Eˣ := Units.map q.toMonoidHom u
  have hq : IsOpenQuotientMap q := QuotientRing.isOpenQuotientMap_mk J
  have ho : IsOpen (R : Set E) := hq.isOpenMap _ (isOpen_powerBoundedSubring D)
  have hbound : IsBounded (R : Set E) :=
    IsUniform.isBounded_powerBoundedSubring.image_of_isTateRing hq.continuous.continuousAt
  have hp : IsTopologicallyNilpotent (π : E) :=
    hη.1.isTopologicallyNilpotent.map hq.continuous
  have hall := he'.and (hη.2.1.and (hη.2.2 (↑u⁻¹ : D)))
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hall
  refine ⟨R, π, min ε 1, ho, hbound, hp, lt_min hε one_pos, ?_⟩
  intro d hd
  obtain ⟨hdε, hd₁⟩ := lt_min_iff.mp hd
  obtain ⟨hdφ, ⟨hc, hu⟩, hsmall⟩ := h (show dist d 0 < ε by rwa [dist_zero_right])
  let ι := algebraMap (Disc K σ) (Disc K (Option σ))
  have hfix (x) : η d ((t.comp ι) x) = (t.comp ι) x := by
    rw [RingHom.comp_apply, hdφ]
    exact congrArg t (hcoeff d x)
  obtain ⟨F, hF, hmk⟩ := descend_action (t.comp ι) I (η d) hc hfix
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · change F (q u) = q u
    exact (hmk _).trans (congrArg q hu)
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Subring.mem_map.mp hz
    let y := (↑u⁻¹ : D) * (x - η d x)
    have hy : y ∈ powerBoundedSubring D := mem_powerBoundedSubring.mpr (hsmall hx).2.2
    refine ⟨q y, Subring.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
    change q x - F (q x) = q u * q y
    rw [show F (q x) = q (η d x) from hmk _, ← map_sub, ← map_mul]
    simp [y, ← mul_assoc]
  · intro a
    let v := var K σ
    have hs : (φ d).toRingHom.comp ι = ι := RingHom.ext (hcoeff d)
    change F (q (t (f.eval₂ ι (v + algebraMap K _ a)))) =
      q (t (f.eval₂ ι (v + algebraMap K _ (a + d))))
    rw [show ∀ x, F (q x) = q (η d x) from hmk, hdφ, Polynomial.hom_eval₂, hs]
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, v, map_add, hX d hd₁.le,
      AlgHom.commutes, add_assoc, add_comm (algebraMap K _ d) (algebraMap K _ a)]

end Scalar
end LocalPerfectoid.ScottishBook.Ind32
