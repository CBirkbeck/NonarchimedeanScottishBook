module

public import LocalPerfectoid.Questions.Q09.AnalyticOpen
public import LocalPerfectoid.Questions.Q09.LaurentDescent
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Automatic strictness of analytic cuts -/

@[expose] public section
noncomputable section

namespace ScottishNine.Analytic

open ScottishNine.Laurent TauCeti.Huber Topology Filter ScottishThirty.Patching

/-- Analyticity is preserved by continuous ring homomorphisms. -/
theorem span_map {A B : Type*} [CommRing A] [CommRing B]
    [TopologicalSpace A] [TopologicalSpace B]
    (hA : Ideal.span {x : A | IsTopologicallyNilpotent x} = ⊤)
    {f : A →+* B} (hf : Continuous f) :
    Ideal.span {y : B | IsTopologicallyNilpotent y} = ⊤ := by
  have h := congrArg (Ideal.map f) hA
  rw [Ideal.map_span, Ideal.map_top] at h
  refine top_unique (h.ge.trans (Ideal.span_mono ?_))
  rintro _ ⟨x, hx : IsTopologicallyNilpotent x, rfl⟩
  exact hx.map hf

section Complete

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [UniformSpace A] [UniformSpace B] [UniformSpace C] [UniformSpace D]
    [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing D]
    [IsUniformAddGroup A] [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup D]
    [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
    [IsHuberRing A] [IsHuberRing B] [IsHuberRing C] [IsHuberRing D]
    [T0Space B] [T0Space C] [T0Space D]
    {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}

private theorem metrizable [T0Space A] : TopologicalSpace.IsCompletelyMetrizableSpace A := by
  have : (uniformity A).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  infer_instance

/-- The two arrows of a continuous algebraic cut are automatically strict over
complete Hausdorff Huber rings when the base is analytic. -/
theorem strict_of_complete (hA : Ideal.span {x : A | IsTopologicallyNilpotent x} = ⊤)
    (H : Cut l r p q) (hl : Continuous l) (hr : Continuous r)
    (hp : Continuous p) (hq : Continuous q) : StrictCut l r p q := by
  have := metrizable (A := B)
  have := metrizable (A := C)
  have := metrizable (A := D)
  refine ⟨H, hp, hq, ?_, ?_⟩
  · let := (l.prod r).toAlgebra
    have : ContinuousConstSMul A (B × C) := ⟨fun a ↦ continuous_const.mul continuous_id⟩
    let F := Algebra.linearMap A (B × C)
    have he : (F : A → B × C) = l.prod r := rfl
    have hc : Continuous F := hl.prodMk hr
    have hcl := closed_diag H hp hq
    refine ⟨isEmbedding_iff_isStrictMap_injective.mpr ⟨?_, ?_⟩, hcl⟩
    · rw [← he]
      exact isStrictMap_of_isClosed_range hA F hc.continuousAt hcl
    · exact fun _ _ e ↦ H.sep _ _ (congrArg Prod.fst e) (congrArg Prod.snd e)
  · let := l.toAlgebra
    let := r.toAlgebra
    let := (p.comp l).toAlgebra
    have : ContinuousSMul A B := ⟨(hl.comp continuous_fst).mul continuous_snd⟩
    have : ContinuousSMul A C := ⟨(hr.comp continuous_fst).mul continuous_snd⟩
    have : ContinuousConstSMul A D := ⟨fun a ↦ continuous_const.mul continuous_id⟩
    let G : (B × C) →ₗ[A] D :=
      { toFun := delta p q
        map_add' := by
          intro x y
          simp [delta]
          abel
        map_smul' := by
          intro a z
          change p (l a * z.1) - q (r a * z.2) = p (l a) * (p z.1 - q z.2)
          rw [map_mul, map_mul, H.comm, mul_sub] }
    have hc : Continuous G := (hp.comp continuous_fst).sub (hq.comp continuous_snd)
    apply isOpenMap hA G _ hc.continuousAt
    intro d
    obtain ⟨b, c, hbc⟩ := H.diff d
    exact ⟨(b, c), hbc⟩

end Complete

end ScottishNine.Analytic

end
