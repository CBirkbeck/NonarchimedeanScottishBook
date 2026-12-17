module

public import LocalPerfectoid.Questions.Q09.LaurentDescent
public import LocalPerfectoid.Shared.NineQuestion

@[expose] public section
noncomputable section
namespace ScottishNine.Analytic
open TauCeti.Huber TauCeti.Huber.PairOfDefinition Topology Filter UniformSpace
open TauCeti.ValuationSpectrum ScottishBookQuestions LocalPerfectoid.IntegralChoice
open scoped Pointwise
attribute [local instance] Classical.decEq

/-! # Detecting the topology with a bounded neighbourhood on the source -/

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsHuberRing A]

/-- In an analytic Huber ring a bounded set containing a neighbourhood for
a coarser ring topology detects convergence. The coarser filter need only
be stable under multiplication by constants. -/
theorem detect (hA : Ideal.span {s : A | IsTopologicallyNilpotent s} = ⊤)
    (F : Filter A) (hm : ∀ c : A, Tendsto (c * ·) F F)
    {E : Set A} (hb : TauCeti.Huber.IsBounded E) (h : E ∈ F) : F ≤ 𝓝 0 := by
  intro U hU
  obtain ⟨V,hV⟩ := NonarchimedeanAddGroup.is_nonarchimedean U hU
  let I : Ideal A :=
    { carrier := {s | ∀ᶠ x in F, s * x ∈ V}
      zero_mem' := Eventually.of_forall fun x => by simp
      add_mem' := by
        intro a b ha hb
        exact (Eventually.and ha hb).mono fun x hx => by
          rw [add_mul]; exact V.add_mem hx.1 hx.2
      smul_mem' := by
        intro c s hs
        exact ((hm c).eventually hs).mono fun x hx => by
          rw [smul_eq_mul, mul_comm c, mul_assoc]; exact hx }
  have hi : I = ⊤ := by
    rw [← Ideal.radical_eq_top]
    apply top_unique
    rw [← hA]
    apply Ideal.span_le.mpr
    intro s hs
    obtain ⟨n,hn⟩ := hb.exists_pow_mul_subset hs (V.isOpen.mem_nhds V.zero_mem)
    exact ⟨n, (eventually_mem_set.mpr h).mono fun x hx =>
      hn (Set.mul_mem_mul (Set.mem_singleton (s ^ n)) hx)⟩
  have hi' : ∀ᶠ x in F, (1 : A) * x ∈ V :=
    show (1 : A) ∈ I from hi.symm ▸ (Submodule.mem_top : (1 : A) ∈ (⊤ : Ideal A))
  exact hi'.mono fun x hx => hV (by simpa using hx)

/-- A homomorphism from a uniform analytic Huber ring induces the original
topology if some neighbourhood pulls back into the power-bounded subring. -/
theorem inducing [IsUniform A]
    (hA : Ideal.span {s : A | IsTopologicallyNilpotent s} = ⊤)
    {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    (f : A →+* B) (hf : Continuous f)
    (hb : {a : A | IsPowerBounded a} ∈ Filter.comap f (𝓝 0)) :
    IsInducing f := by
  apply IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr
  refine le_antisymm (hf.tendsto' 0 0 (map_zero f)).le_comap
    (detect hA _ (fun c => ?_) IsUniform.isBounded_setOf_isPowerBounded hb)
  rw [tendsto_comap_iff]
  simpa only [Function.comp_def, map_mul] using
    ((continuous_const_mul (f c)).tendsto' 0 0 (mul_zero _)).comp
      (tendsto_comap : Tendsto f (Filter.comap f (𝓝 0)) (𝓝 0))

end ScottishNine.Analytic
end
