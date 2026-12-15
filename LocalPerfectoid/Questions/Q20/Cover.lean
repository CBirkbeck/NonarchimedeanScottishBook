module
public import LocalPerfectoid.Questions.Q20.CollisionFamily
public import LocalPerfectoid.Questions.Q20.Residues
public import LocalPerfectoid.Questions.Q20.Evaluation
public import LocalPerfectoid.Questions.Q03.InvariantFixed

/-! # Descent from a perfectoid finite-group cover -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Descent
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology
open scoped Pointwise

variable {A P : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
    [CommRing P] [UniformSpace P] [IsTopologicalRing P] [IsTateRing P] [Algebra A P]
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G P] [ContinuousConstSMul G P]
    [Algebra.IsInvariant A P G] (h : IsEmbedding (algebraMap A P))

omit [IsTateRing A] [IsTopologicalRing A] [IsTopologicalRing P] [IsTateRing P] in
include h in
lemma pb_reflect {a : A} (ha : IsPowerBounded (algebraMap A P a)) : IsPowerBounded a := by
  let f := algebraMap A P
  rw [isPowerBounded_iff,isBounded_iff] at ha ⊢
  intro U hU
  rw [h.isInducing.nhds_eq_comap,Filter.mem_comap,map_zero] at hU
  obtain ⟨W,hW,hWU⟩ := hU
  obtain ⟨V,hV,hVW⟩ := ha W hW
  refine ⟨f ⁻¹' V,h.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero]),?_⟩
  rintro _ ⟨v,hv,_,⟨n,rfl⟩,rfl⟩
  apply hWU
  rw [Set.mem_preimage,map_mul,map_pow]
  exact hVW (Set.mul_mem_mul hv ⟨n,rfl⟩)

include h G in
lemma pb_cover :
    ∃ s : powerBoundedSubring A →+* powerBoundedSubring P,
      (∀ a, (s a : P) = algebraMap A P (a:A)) ∧ s.IsIntegral := by
  obtain ⟨π,hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  let s := ((algebraMap A P).comp (powerBoundedSubring A).subtype).codRestrict
    (powerBoundedSubring P) (fun a ↦ mem_powerBoundedSubring.mpr <|
      IsPowerBounded.map_of_isPseudoUniformizer hπ h.continuous.continuousAt
        (mem_powerBoundedSubring.mp a.property))
  let := s.toAlgebra
  have : Algebra.IsInvariant (powerBoundedSubring A) (powerBoundedSubring P) G := by
    constructor
    intro b hb
    obtain ⟨a,ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G) b.val
      (fun g ↦ congrArg Subtype.val (hb g))
    have hm := pb_reflect h (a := a) (by rw [ha];exact mem_powerBoundedSubring.mp b.property)
    exact ⟨⟨a,mem_powerBoundedSubring.mpr hm⟩,Subtype.ext ha⟩
  have := Algebra.IsInvariant.isIntegral (powerBoundedSubring A) (powerBoundedSubring P) G
  exact ⟨s,fun _ ↦ rfl,fun _ ↦ Algebra.IsIntegral.isIntegral _⟩


end ScottishTwenty.Descent

namespace ScottishTwenty.Descent
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Polynomial

variable {p : ℕ} [Fact p.Prime] {A B P ι : Type} [CommRing A] [CommRing B]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [Algebra A B] [Algebra.IsIntegral A B]
    [CommRing P] [UniformSpace P] [IsUniformAddGroup P] [IsTopologicalRing P]
    [IsTateRing P] [CompleteSpace P] [T2Space P] [IsPerfectoidTateRing p P]
    [Algebra A P] (G : Type) [Group G] [Fintype G] [MulSemiringAction G P]
    [ContinuousConstSMul G P] [SMulCommClass G A P] [Algebra.IsInvariant A P G]
    (h : IsEmbedding (algebraMap A P)) [Fintype ι]

include G h in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem presentation_of_evaluation (v : PseudoUniformizerRoots p A) (b : plus A B)
    (hs : SwanSeminormal B) (x : ι → P) (hbd : ∀ i, x i ∈ powerBoundedSubring P)
    {R : Type} [CommRing R] [Algebra B R] [Algebra.IsIntegral B R] [IsReduced R]
    (hinj : Function.Injective (algebraMap B R)) (e : (ι → P) →+* R)
    (he : ∀ a : A, e (fun _ ↦ algebraMap A P a) = algebraMap B R (algebraMap A B a))
    (hb : e x = algebraMap B R b.val) : HasPresentation p v b := by
  let : MulAction G (G × ι) := {
    smul g i := (g * i.1,i.2)
    mul_smul g g' i := Prod.ext (mul_assoc _ _ _) rfl
    one_smul i := Prod.ext (one_mul _) rfl }
  let y : G × ι → P := fun t ↦ t.1 • x t.2
  let E := e.comp (RingHom.pi (fun i : ι ↦ Pi.evalRingHom (fun _ ↦ P) ((1:G),i)))
  obtain ⟨s,hse,hsi⟩ := pb_cover G h
  have hv : IsPseudoUniformizer (v.rootPB 0 : A) := by
    simpa only [v.coe_rootPB] using v.isPseudoUniformizer_root 0
  have hp (g : G) (a : P) (ha : a ∈ powerBoundedSubring P) :
      g • a ∈ powerBoundedSubring P := IsInvariantSubring.smul_mem g ha
  apply presentation_of_family v b hs (integral_perfect_residue p A) s hsi _ _ hp y _ _ hinj E
  · intro a ha
    obtain ⟨a,rfl⟩ := Algebra.IsInvariant.isInvariant (A := A) a ha
    exact ⟨algebraMap A B a,(he a).symm⟩
  · intro a
    rw [hse]
    exact he a.val
  · change e (fun i ↦ (1:G) • x i) = _
    simpa only [one_smul] using hb
  · rw [hse]
    exact hv.map h.continuous
  · intro a g
    rw [hse,smul_algebraMap]
  · exact fun g i ↦ (mul_smul g i.1 (x i.2)).symm
  · exact fun i ↦ hp _ _ (hbd _)

include G h in
theorem presentation_of_splitting (v : PseudoUniformizerRoots p A) (b : plus A B)
    (hs : SwanSeminormal B) (x : ι → P) (hbd : ∀ i, x i ∈ powerBoundedSubring P)
    (F : A[X]) (hb : aeval b.val F = 0)
    (hx : F.map (algebraMap A P) = ∏ i, (X - C (x i))) : HasPresentation p v b := by
  have := Algebra.IsInvariant.isIntegral A P G
  have := reduced_of_swan hs
  obtain ⟨R,_,_,_,_,hi,e,he,he'⟩ := evaluation b.val x F hb hx h.injective
  exact presentation_of_evaluation G h v b hs x hbd hi e he he'

end ScottishTwenty.Descent
end
