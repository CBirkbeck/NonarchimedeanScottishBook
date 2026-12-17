module
public import LocalPerfectoid.Questions.Q20.SharpHull

/-! # The perfectoid source receives each perfectoid completion over the base -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Image
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Envelope
open scoped Pointwise

variable {A B C : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A]
    [IsTateRing A] [CommRing B] [Algebra A B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CommRing C] [Algebra A C] [Algebra.IsIntegral A C]
    {p : ℕ} [hp : Fact p.Prime]
    {w : powerBoundedSubring A} {hw : IsPseudoUniformizer (w : A)}
    (HB : (𝓝 (0 : B)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (parameter B w) B n : Set B))

omit [IsUniformAddGroup B] in
include HB hw in
lemma continuous_constants [IsUniform A] :
    Continuous (algebraMap A B) := by
  have hh := hw.hasBasis_nhds_zero (PairOfDefinition.ofIsPseudoUniformizer _
    (isOpen_powerBoundedSubring _) IsUniform.isBounded_powerBoundedSubring hw w.property)
  rw [PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition] at hh
  apply continuous_of_continuousAt_zero (algebraMap A B)
  rw [ContinuousAt, map_zero]
  apply (hh.tendsto_iff HB).mpr
  intro n _
  refine ⟨n, trivial, ?_⟩
  rintro x hx
  obtain ⟨a, ha, rfl⟩ := Set.mem_smul_set.mp hx
  exact (mem_nhd (A := A) (B := B) (w := w) n _).mpr
    ⟨algebraMap (powerBoundedSubring A) (plus A B) ⟨a, ha⟩, by
      change algebraMap A B (w : A) ^ n * algebraMap A B a = algebraMap A B ((w : A) ^ n * a)
      rw [map_mul, map_pow]⟩

local notation "i" => (Completion.coeRingHom : B →+* Completion B)

include HB in
theorem hit (D : Subring (Completion B)) (hd : IsClosed (D : Set (Completion B)))
    (ha : ∀ a, i (algebraMap A B a) ∈ D)
    (hr : ∀ r : system p (Completion B), r.val 0 ∈ D)
    (g : C →ₐ[A] B) (hc : PerfectoidCompletion C w p hw) (x : C) : i (g x) ∈ D := by
  let := localize C w hw
  let : UniformSpace C := awayUniformSpace (parameter C w) C
  let : IsUniformAddGroup C := isUniformAddGroup_awayUniformSpace (π := parameter C w)
  let : IsTopologicalRing C := isTopologicalRing_awayTopology (π := parameter C w)
  have HC := hasBasis_nhds_zero_awayTopology (π := parameter C w) (A := C)
  let : IsTateRing C := isTateRing_of_hasBasis HC
  have : IsPerfectoidTateRing p (Completion C) := hc.2
  let k := (i).comp g.toRingHom
  have hk : Continuous k := (Completion.continuous_coe B).comp (continuous_plus g HC HB)
  let f := Completion.extensionHom k hk
  have hf : Continuous f := Completion.continuous_extension
  let j := (Completion.coeRingHom : C →+* Completion C)
  let u := Units.map (j.comp (algebraMap A C)).toMonoidHom hw.isUnit.unit
  have hju : Continuous j := Completion.continuous_coe C
  have hu : IsPseudoUniformizer (u : Completion C) :=
    (isPseudoUniformizer_algebraMap_of_hasBasis HC).map hju
  have hi : f (↑u⁻¹) ∈ D := by
    change f (j (algebraMap A C (↑hw.isUnit.unit⁻¹))) ∈ D
    rw [show ∀ c, f (j c) = k c from Completion.extensionHom_coe _ _]
    change i (g _) ∈ D
    rw [g.commutes]
    exact ha _
  exact (Completion.extensionHom_coe k hk x) ▸
    contains p D hd hr f hf u hu.isTopologicallyNilpotent hi (j x)

end ScottishTwenty.Image
end
