module
public import LocalPerfectoid.Questions.Q32.Strict
public import LocalPerfectoid.Questions.Q32.Gauge

/-! # The completed tensor product is a continuous module retract
We only need a map back into the weighted series on the original tensor.
Its composite with the forward map is determined by the two coprojections. -/

@[expose] public section
noncomputable section
namespace ScottishThirtyTwo.Laurent
open UniformSpace IsUltrametricDist Filter Topology
open TauCeti TauCeti.Huber TauCeti.Perfectoid
variable {A B K : Type} [NormedCommRing A] [IsUltrametricDist A]
    [NormedCommRing B] [IsUltrametricDist B] {I : Submodule ℚ ℝ}
    [NontriviallyNormedField K] [IsUltrametricDist K]
open TauCeti.Huber.CompletedTensor LocalPerfectoid.ScottishBook
open LocalPerfectoid.ScottishBook.Desc32 LocalPerfectoid.ScottishBook.Ind32

variable [CompleteSpace K] [CompleteSpace A] [CompleteSpace B] [NormedAlgebra K A]
  [NormedAlgebra K B]
  [IsAdicHom (algebraMap K A)] [IsAdicHom (algebraMap K B)]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
theorem retract (h : Disjoint (valueSpace K) I) :
    letI := field h
    letI := over h A
    letI := over h B
    letI := IsTateRing.of_normedAlgebra (Series K I) (Series A I)
    letI := IsTateRing.of_normedAlgebra (Series K I) (Series B I)
    letI := tensorDiscAdic (Series K I) (Series A I)
    letI := tensorDiscAdic (Series K I) (Series B I)
    ∃ i : CompletedTensor K A B →+* CompletedTensor (Series K I) (Series A I) (Series B I),
      LinearlySplit i := by
  let := field h
  let := over h A
  let := over h B
  let L := Series K I
  let D := Series A I
  let E := Series B I
  let := IsTateRing.of_normedAlgebra L D
  let := IsTateRing.of_normedAlgebra L E
  let := tensorDiscAdic L D
  let := tensorDiscAdic L E
  let R := CompletedTensor K A B
  let S := CompletedTensor L D E
  let f := inl K A B
  let g := inr K A B
  let F := inl L D E
  let G := inr L D E
  have he : (F.comp (c I)).comp (algebraMap K A) =
      (G.comp (c I)).comp (algebraMap K B) := by
    ext a
    change F (c I (algebraMap K A a)) = G (c I (algebraMap K B a))
    rw [← extend_c I (baseBound K A),← extend_c I (baseBound K B)]
    exact RingHom.congr_fun (inl_comp_algebraMap L D E) (c I a)
  have hc₁ : Continuous (F.comp (c I)) := (continuous_inl L D E).comp (c_cont _)
  have hc₂ : Continuous (G.comp (c I)) := (continuous_inr L D E).comp (c_cont _)
  let i : R →+* S := lift _ _ he hc₁ hc₂
  have hi : Continuous i := continuous_lift _ _ _ _ _
  obtain ⟨d,u,hu,hr⟩ := chooseGauge (algebraMap K R) ((continuous_inl K A B).comp
    (continuous_algebraMap K A))
  let := tateNormedCommRing d
  have := isUltrametricDist_tateNormedCommRing d
  have hf : Bdd f := gauge_bound d u f (continuous_inl K A B) hu hr
  have hg : Bdd g := gauge_bound d u g (continuous_inr K A B)
    (by rw [← inl_comp_algebraMap]; exact hu) hr
  have hh : (extend I hf).comp (algebraMap L D) = (extend I hg).comp (algebraMap L E) := by
    refine extend_unique _ _ ?_ ?_ ?_
    · exact (extend_cont I hf).comp (continuous_algebraMap L D)
    · exact (extend_cont I hg).comp (continuous_algebraMap L E)
    intro j a
    change extend I hf (extend I (baseBound K A) (term j a)) =
      extend I hg (extend I (baseBound K B) (term j a))
    rw [extend_term,extend_term,extend_term,extend_term]
    exact congrArg (term j) (RingHom.congr_fun (inl_comp_algebraMap K A B) a)
  let j : S →+* Series R I := lift _ _ hh (extend_cont _ _) (extend_cont _ _)
  have hj : Continuous j := continuous_lift _ _ _ _ _
  have hij : j.comp i = c I := by
    refine CompletedTensor.hom_ext (f := j.comp i) (hj.comp hi) (c_cont _) ?_ ?_
    · ext a
      simp only [RingHom.comp_apply,i,lift_inl]
      exact (lift_inl _ _ hh _ _ (c I a)).trans (extend_c I hf a)
    · ext b
      simp only [RingHom.comp_apply,i,lift_inr]
      exact (lift_inr _ _ hh _ _ (c I b)).trans (extend_c I hg b)
  obtain ⟨_,r,hc,h1,hl⟩ := split (A := R) I
  refine ⟨i,hi,r.comp j.toAddMonoidHom,hc.comp hj,?_,?_⟩
  · change r (j 1) = 1
    rw [map_one,h1]
  intro a b
  change r (j (i a * b)) = a * r (j b)
  rw [map_mul,← RingHom.comp_apply,hij,hl]

end ScottishThirtyTwo.Laurent
end
