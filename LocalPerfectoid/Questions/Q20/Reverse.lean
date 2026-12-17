module
public import LocalPerfectoid.Questions.Q20.PrimeSplit

/-! # Frobenius on integral elements before separated completion -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Envelope
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] {p : ℕ} [Fact p.Prime]
    [IsPerfectoidTateRing p (Completion B)]
local notation "i" => (Completion.coeRingHom : B →+* Completion B)

/-- Frobenius surjectivity reflects from the separated completion at every
open principal precision dividing p, even in the presence of p-torsion. -/
theorem reflect_frobenius {S : Subring B} (hS : IsRingOfIntegralElements S)
    (v : S) (hv : IsUnit v.val) (hd : v ∣ (p : S)) (x : S) :
    ∃ y : S, v ∣ x - y ^ p := by
  let T := (S.map (i)).topologicalClosure
  have ht : IsRingOfIntegralElements T := hS.completion
  have : IsIntegralPerfectoid p T := ht.isIntegralPerfectoid
  let j := (i).comp S.subtype
  let F : S →+* T := j.codRestrict T fun a ↦ Subring.le_topologicalClosure _
    ⟨a.val, a.property, rfl⟩
  obtain ⟨a, ha⟩ := IsIntegralPerfectoid.exists_natCast_dvd_sub_pow (p := p) (F x)
  have hd' := map_dvd F hd
  rw [map_natCast] at hd'
  obtain ⟨b, hb⟩ := hd'.trans ha
  obtain ⟨u, hu⟩ := hv.exists_right_inv
  let f := fun t : Completion B ↦ i u * (i x.val - t ^ p)
  have hf : Continuous f := continuous_const.mul (continuous_const.sub (continuous_id.pow _))
  have hfa : f a.val = b.val := by
    have he := congrArg T.subtype hb
    rw [map_sub, map_pow, map_mul] at he
    change i x.val - a.val ^ p = i v.val * b.val at he
    unfold f
    rw [he, ← mul_assoc, ← map_mul, mul_comm u, hu, map_one, one_mul]
  obtain ⟨z, hz, hz'⟩ := Completion.denseRange_coe.exists_mem_open
    (ht.isOpen.inter (ht.isOpen.preimage hf))
    ⟨a.val, a.property, show f a.val ∈ T by rw [hfa]; exact b.property⟩
  have mem {t : B} (h : i t ∈ T) : t ∈ S := by
    have hc : IsClosed (S : Set B) := S.toAddSubgroup.isClosed_of_isOpen hS.isOpen
    rw [← SetLike.mem_coe, ← hc.closure_eq,
      (Completion.isUniformInducing_coe B).isInducing.closure_eq_preimage_closure_image]
    exact h
  have hz'' : i (u * (x.val - z ^ p)) ∈ T := by
    rw [map_mul, map_sub, map_pow]
    exact hz'
  refine ⟨⟨z, mem hz⟩, ⟨_, mem hz''⟩, Subtype.ext ?_⟩
  change x.val - z ^ p = v.val * (u * (x.val - z ^ p))
  rw [← mul_assoc, hu, one_mul]

end ScottishTwenty.Envelope

namespace ScottishTwenty.Envelope
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace

variable {A B : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B] {p : ℕ} [Fact p.Prime]
    {w : powerBoundedSubring A} {hw : IsPseudoUniformizer (w : A)}

theorem reflect_plus (h : PerfectoidCompletion B w p hw)
    (v : plus A B) (hv : IsUnit v.val) (hd : v ∣ (p : plus A B)) :
    ∀ x : plus A B, ∃ y : plus A B, v ∣ x - y ^ p := by
  let := localize B w hw
  let : UniformSpace B := awayUniformSpace (parameter B w) B
  let : IsUniformAddGroup B := isUniformAddGroup_awayUniformSpace (π := parameter B w)
  let : IsTopologicalRing B := isTopologicalRing_awayTopology (π := parameter B w)
  have basis := hasBasis_nhds_zero_awayTopology (π := parameter B w) (A := B)
  let : IsTateRing B := isTateRing_of_hasBasis basis
  have : IsPerfectoidTateRing p (Completion B) := h.2
  let S := (plus A B).toSubring
  have he : ((algebraMap (plus A B) B).range : Set B) = (S : Set B) := by
    ext b
    exact ⟨by rintro ⟨x, rfl⟩; exact x.property, fun hb ↦ ⟨⟨b, hb⟩, rfl⟩⟩
  have ho := isOpen_range_algebraMap_of_hasBasis basis
  have hb := isBounded_range_algebraMap_of_hasBasis basis
  rw [he] at ho hb
  have hS : IsRingOfIntegralElements S := by
    refine ⟨ho, show IsIntegrallyClosedIn (plus A B) B from inferInstance, ?_⟩
    intro x hx
    apply mem_powerBoundedSubring.mpr
    rw [isPowerBounded_iff]
    exact hb.subset (by rintro _ ⟨n, rfl⟩; exact S.pow_mem hx n)
  exact reflect_frobenius hS v hv hd

end ScottishTwenty.Envelope
end
