module
public import LocalPerfectoid.Questions.Q20.FiniteQuestion
public import LocalPerfectoid.Questions.Q20.ActionAny
public import LocalPerfectoid.Questions.Q20.Applications
public import LocalPerfectoid.Questions.Q20.Specialize

/-! # Continuous extension from the Swan seminormalization -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000


open scoped Pointwise

variable {A B D P : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A]
    [IsTateRing A] [CommRing B] [Algebra A B] [CommRing D] [UniformSpace D]
    [IsUniformAddGroup D] [IsTopologicalRing D] [Algebra A D] [CommRing P] [UniformSpace P]
    [IsUniformAddGroup P] [IsTopologicalRing P] [IsTateRing P]
    {w : powerBoundedSubring A} (hw : IsPseudoUniformizer (w : A))
    (hb : (𝓝 (0:D)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (parameter D w) D n : Set D))

omit [IsUniformAddGroup D] [IsUniformAddGroup P] in
include hw hb in
theorem continuous_of_scalars [IsUniform P] (g : D →+* P)
    (hf : Continuous (g.comp (algebraMap A D))) : Continuous g := by
  let f := g.comp (algebraMap A D)
  let F := f.restrict (powerBoundedSubring A) (powerBoundedSubring P) fun _ h ↦
    mem_powerBoundedSubring.mpr ((mem_powerBoundedSubring.mp h).map_of_isTateRing hf.continuousAt)
  have hm : (algebraMap (powerBoundedSubring P) P).comp F =
      g.comp (algebraMap (powerBoundedSubring A) D) := RingHom.ext fun _ ↦ rfl
  have hv : IsPseudoUniformizer (f w) := hw.map hf
  have hw' : f w ∈ powerBoundedSubring P := (F w).property
  have hh := hv.hasBasis_nhds_zero (PairOfDefinition.ofIsPseudoUniformizer _
    (isOpen_powerBoundedSubring _) IsUniform.isBounded_powerBoundedSubring hv hw')
  rw [PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition] at hh
  apply continuous_of_continuousAt_zero g
  rw [ContinuousAt,map_zero]
  apply (hb.tendsto_iff hh).mpr
  intro n _
  refine ⟨n,trivial,fun x hx ↦ ?_⟩
  obtain ⟨c,rfl⟩ := (Envelope.mem_nhd (A := A) (w := w) (B := D) n x).mp hx
  have h := IsIntegral.map_of_comp_eq F g hm
    (show IsIntegral (powerBoundedSubring A) c.val from c.property)
  obtain ⟨z,hz⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral h
  refine Set.mem_smul_set.mpr ⟨g c.val, hz ▸ z.property, ?_⟩
  rw [map_mul,map_pow]
  rfl

include hw hb in
theorem extend_swan (j : B →ₐ[A] D) (hj : Subintegral j.toRingHom)
    [CompleteSpace P] [T2Space P] [IsUniform P] (hs : SwanSeminormal P)
    (f : B →+* P) (hf : Continuous (f.comp (algebraMap A B))) :
    ∃! k : Completion D →+* P, Continuous k ∧ ∀ b, k (j b : Completion D) = f b := by
  have : IsReduced P := IsUniform.isReduced
  obtain ⟨g,hg⟩ := hj.swanMap.lift hs f
  have hgj (b : B) : g (j b) = f b := DFunLike.congr_fun hg b
  have hgc : Continuous g := by
    apply continuous_of_scalars hw hb
    rwa [show g.comp (algebraMap A D) = f.comp (algebraMap A B) from
      RingHom.ext fun a ↦ by simp only [RingHom.comp_apply,← j.commutes,hgj]]
  let k := Completion.extensionHom g hgc
  have hk : Continuous k := Completion.continuous_extension
  have he (x : D) : k x = g x := Completion.extensionHom_coe _ _ _
  refine ⟨k,⟨hk,fun b ↦ (he _).trans (hgj b)⟩,?_⟩
  rintro u ⟨hu,hu'⟩
  have h : u.comp Completion.coeRingHom = g := hj.unique _ _ fun b ↦ (hu' b).trans (hgj b).symm
  apply RingHom.ext
  intro z
  exact Completion.induction_on z (isClosed_eq hu hk) fun x ↦
    (DFunLike.congr_fun h x).trans (he x).symm

end ScottishTwenty.Shell
end
