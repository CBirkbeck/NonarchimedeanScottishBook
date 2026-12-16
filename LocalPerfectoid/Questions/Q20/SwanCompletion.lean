module
public import LocalPerfectoid.Questions.Q20.SwanClosure
public import LocalPerfectoid.Questions.Q20.EnvelopeTopology
public import TauCeti.RingTheory.Huber.Completion.Uniform

/-! # Transfer from a perfectoid completion to a subintegral extension of any quotient -/

@[expose] public section
noncomputable section
namespace ScottishTwenty
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Envelope
open scoped nonZeroDivisors

variable {A B C D : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A]
    [IsTateRing A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [CommRing C] [Algebra A C] [Algebra.IsIntegral A C] [CommRing D]
    {p : ℕ} [hp : Fact p.Prime]
    {w : powerBoundedSubring A} {hw : IsPseudoUniformizer (w:A)}

set_option maxHeartbeats 1200000
omit [Algebra.IsIntegral A C] [Algebra.IsIntegral A B] in
private theorem continuous_plus [UniformSpace C] [IsTopologicalRing C]
    [UniformSpace B] [IsTopologicalRing B] (g : C →ₐ[A] B)
    (HC : (𝓝 (0:C)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (parameter C w) C n : Set C))
    (HB : (𝓝 (0:B)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (parameter B w) B n : Set B)) : Continuous g := by
  apply continuous_of_continuousAt_zero g
  rw [ContinuousAt,map_zero]
  apply HC.tendsto_iff HB |>.mpr
  intro n _
  refine ⟨n,trivial,?_⟩
  intro x hx
  have hhx : x ∈ awayNhd (parameter C w) C n := hx
  obtain ⟨b,hb⟩ := (mem_nhd (A := A) (B := C) (w := w) n x).mp hhx
  have hh := (show IsIntegral (powerBoundedSubring A) b.val from b.property).map
    (g.restrictScalars (powerBoundedSubring A))
  change g x ∈ awayNhd (parameter B w) B n
  refine (mem_nhd (A := A) (w := w) (B := B) n (g x)).mpr ⟨⟨g b.val,hh⟩,?_⟩
  change algebraMap A B (w:A)^n*g b.val=g x
  rw [← hb,map_mul,map_pow,g.commutes]

/-- The map from the perfectoid source can have arbitrary kernel. Its
image only needs to contain a subring over which the target is subintegral. -/
theorem perfectoid_of_subintegral_image (g : C →ₐ[A] B) (hc : PerfectoidCompletion C w p hw)
    {j : D →+* B} (hj : Subintegral j) (he : ∀ d, ∃ c, g c = j d) :
    PerfectoidCompletion B w p hw := by
  let := localize C w hw
  let := localize B w hw
  let : UniformSpace C := awayUniformSpace (parameter C w) C
  let : IsUniformAddGroup C := isUniformAddGroup_awayUniformSpace (π := parameter C w)
  let : IsTopologicalRing C := isTopologicalRing_awayTopology (π := parameter C w)
  have HC := hasBasis_nhds_zero_awayTopology (π := parameter C w) (A := C)
  let : IsTateRing C := isTateRing_of_hasBasis HC
  let : UniformSpace B := awayUniformSpace (parameter B w) B
  let : IsUniformAddGroup B := isUniformAddGroup_awayUniformSpace (π := parameter B w)
  let : IsTopologicalRing B := isTopologicalRing_awayTopology (π := parameter B w)
  have HB := hasBasis_nhds_zero_awayTopology (π := parameter B w) (A := B)
  let : IsTateRing B := isTateRing_of_hasBasis HB
  have : IsPerfectoidTateRing p (Completion C) := hc.2
  have hu := isPseudoUniformizer_algebraMap_of_hasBasis HB
  have hi : Function.Injective (algebraMap (plus A B) B) := Subtype.val_injective
  have reg : parameter B w ∈ (plus A B)⁰ :=
    mem_nonZeroDivisors_of_injective hi hu.isUnit.mem_nonZeroDivisors
  have hun : IsUniform B := isUniform_of_dvd_of_pow_dvd_pow HB hp.out.one_lt reg
    (fun _ h ↦ (IsIntegrallyClosedIn.pow_dvd_pow_iff hp.out.ne_zero hu.isUnit).mp h)
  let i : B →+* Completion B := Completion.coeRingHom
  let k := i.comp g.toRingHom
  have hk : Continuous k := (Completion.continuous_coe B).comp (continuous_plus g HC HB)
  let f := Completion.extensionHom k hk
  have hf : Continuous f := Completion.continuous_extension
  refine ⟨hun,Image.dense p f hf ?_⟩
  apply Image.dense_subintegral p f hf hj i Completion.denseRange_coe
  intro d
  obtain ⟨c,hc⟩ := he d
  rw [← hc]
  exact Subring.le_topologicalClosure _ ⟨↑c,Completion.extensionHom_coe k hk c⟩

end ScottishTwenty
end
