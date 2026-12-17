module
public import LocalPerfectoid.Questions.Q20.FiniteQuestion

/-! # Specializing perfectoid sources along continuous maps of Tate bases -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Image
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Envelope
open scoped Pointwise

variable {A R B C : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R] [IsTateRing R]
  [CommRing A] [UniformSpace A] [IsTopologicalRing A]
    [IsTateRing A] [IsUniform A] [CommRing B] [Algebra A B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CommRing C] [Algebra R C]
    {p : ℕ} [hp : Fact p.Prime]
    {w : powerBoundedSubring A} {hw : IsPseudoUniformizer (w : A)}
    {v : powerBoundedSubring R} {hv : IsPseudoUniformizer (v : R)}
    {f : R →+* A} (hf : Continuous f)
    (g : C →+* B) (hg : ∀ r, g (algebraMap R C r) = algebraMap A B (f r))
    (HB : (𝓝 (0 : B)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (parameter B w) B n : Set B))

omit [IsUniformAddGroup B] in
include hf hg hw hv HB in
lemma continuous_specialize [UniformSpace C] [IsTopologicalRing C]
    (HC : (𝓝 (0 : C)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (parameter C v) C n : Set C)) : Continuous g := by
  let F := f.restrict (powerBoundedSubring R) (powerBoundedSubring A) fun _ h ↦
    mem_powerBoundedSubring.mpr ((mem_powerBoundedSubring.mp h).map_of_isTateRing hf.continuousAt)
  have hm : (algebraMap (powerBoundedSubring A) B).comp F =
      g.comp (algebraMap (powerBoundedSubring R) C) := RingHom.ext fun x ↦ (hg x.val).symm
  have hh := hw.hasBasis_nhds_zero (PairOfDefinition.ofIsPseudoUniformizer _
    (isOpen_powerBoundedSubring _) IsUniform.isBounded_powerBoundedSubring hw w.property)
  rw [PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition] at hh
  apply continuous_of_continuousAt_zero g
  rw [ContinuousAt, map_zero]
  apply (HC.tendsto_iff HB).mpr
  intro n _
  obtain ⟨m, ht⟩ := ((hv.map hf).isTopologicallyNilpotent.eventually
    (hh.mem_of_mem (i := n) trivial)).exists
  obtain ⟨a, ha, he⟩ := Set.mem_smul_set.mp ht
  refine ⟨m, trivial, fun x hx ↦ ?_⟩
  obtain ⟨c, hc⟩ := (mem_nhd (A := R) (w := v) (B := C) m x).mp hx
  have h := IsIntegral.map_of_comp_eq F g hm
    (show IsIntegral (powerBoundedSubring R) c.val from c.property)
  refine (mem_nhd (A := A) (w := w) (B := B) n _).mpr
    ⟨algebraMap (powerBoundedSubring A) (plus A B) ⟨a, ha⟩ * ⟨g c.val, h⟩, ?_⟩
  change algebraMap A B (w : A) ^ n * (algebraMap A B a * g c.val) = g x
  change (w : A) ^ n * a = f v ^ m at he
  rw [← hc, map_mul, map_pow, hg, ← map_pow (algebraMap A B) (f v), ← he, map_mul, map_pow,
    mul_assoc]

local notation "i" => (Completion.coeRingHom : B →+* Completion B)

include hf hg hw HB in
theorem hit_over [Algebra.IsIntegral R C] (D : Subring (Completion B))
    (hd : IsClosed (D : Set (Completion B)))
    (ha : ∀ a, i (algebraMap A B a) ∈ D)
    (hr : ∀ r : system p (Completion B), r.val 0 ∈ D)
    (hc : PerfectoidCompletion C v p hv) (x : C) : i (g x) ∈ D := by
  let := localize C v hv
  let : UniformSpace C := awayUniformSpace (parameter C v) C
  let : IsUniformAddGroup C := isUniformAddGroup_awayUniformSpace (π := parameter C v)
  let : IsTopologicalRing C := isTopologicalRing_awayTopology (π := parameter C v)
  have HC := hasBasis_nhds_zero_awayTopology (π := parameter C v) (A := C)
  let : IsTateRing C := isTateRing_of_hasBasis HC
  have : IsPerfectoidTateRing p (Completion C) := hc.2
  let k := (i).comp g
  have hk : Continuous k := (Completion.continuous_coe B).comp (continuous_specialize (hv := hv)
    (hw := hw) hf g hg HB HC)
  let f := Completion.extensionHom k hk
  have hf : Continuous f := Completion.continuous_extension
  let j := (Completion.coeRingHom : C →+* Completion C)
  let u := Units.map (j.comp (algebraMap R C)).toMonoidHom hv.isUnit.unit
  have hju : Continuous j := Completion.continuous_coe C
  have hu : IsPseudoUniformizer (u : Completion C) :=
    (isPseudoUniformizer_algebraMap_of_hasBasis HC).map hju
  have hi : f (↑u⁻¹) ∈ D := by
    change f (j (algebraMap R C (↑hv.isUnit.unit⁻¹))) ∈ D
    rw [show ∀ c, f (j c) = k c from Completion.extensionHom_coe _ _]
    change i (g _) ∈ D
    rw [hg]
    exact ha _
  exact (Completion.extensionHom_coe k hk x) ▸
    contains p D hd hr f hf u hu.isTopologicallyNilpotent hi (j x)

end ScottishTwenty.Image
end
