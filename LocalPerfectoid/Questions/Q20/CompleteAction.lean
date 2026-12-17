module
public import LocalPerfectoid.Questions.Q20.EnvelopeAction
public import LocalPerfectoid.Questions.Q20.TwentyTopology

/-! # The fixed ring of the completed algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Envelope
open Function Finset Topology UniformSpace

variable {A B : Type} [CommRing A] [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [Algebra A B] {n : ℕ}
    (hu : IsUnit (n : A)) (g : B →ₐ[A] B) (hg : ∀ z, g^[n] z = z)
    (hf : ∀ b : B, g b = b → ∃ a, b = algebraMap A B a)
    (hc : Continuous g)
local notation "P" => Completion B
local notation "j" => algebraMap A B
local notation "i" => (Completion.coeRingHom : B →+* Completion B)

include hu hg hf hc in
theorem complete_action (h : IsClosed (Set.range ((i).comp j))) :
    ∃ u : P →+* P, Continuous u ∧ (∀ b, u (i b) = i (g b)) ∧
      (∀ z, u^[n] z = z) ∧ (∀ z, u z = z → ∃ a, z = i (j a)) := by
  let e := (i).comp g.toRingHom
  have he : Continuous e := (Completion.continuous_coe B).comp hc
  let u := Completion.extensionHom e he
  have hc' : Continuous u := Completion.continuous_extension
  have h₁ (b : B) : u (i b) = i (g b) := Completion.extensionHom_coe _ _ _
  have h₂ (k : ℕ) (b : B) : u^[k] (i b) = i (g^[k] b) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', iterate_succ_apply' g, ih, h₁]
  refine ⟨u, hc', h₁, fun z ↦ ?_, ?_⟩
  · refine Completion.induction_on z (isClosed_eq (hc'.iterate n) continuous_id) ?_
    intro b
    exact (h₂ _ b).trans (congrArg (i) (hg b))
  let t : P → P := fun z ↦ ∑ k ∈ range n, u^[k] z
  have ht : Continuous t := continuous_finsetSum _ (fun k _ ↦ hc'.iterate k)
  have ht' (z : P) : t z ∈ Set.range ((i).comp j) := by
    refine Completion.induction_on z (h.preimage ht) ?_
    intro b
    obtain ⟨a, ha⟩ := hf _ (cyclic_sum g hg b)
    refine ⟨a, ?_⟩
    change i (j a) = ∑ k ∈ range n, u^[k] (i b)
    rw [← ha, map_sum]
    exact sum_congr rfl fun k _ ↦ (h₂ k b).symm
  intro z hz
  obtain ⟨a, ha⟩ := ht' z
  obtain ⟨b, hb⟩ := hu.dvd (a := a)
  have hz' (k : ℕ) : u^[k] z = z := iterate_fixed hz k
  have hv : IsUnit (n : P) := by rw [← map_natCast ((i).comp j)]; exact hu.map _
  refine ⟨b, hv.mul_left_cancel ?_⟩
  change i (j a) = ∑ k ∈ range n, u^[k] z at ha
  simpa only [hb, map_mul, map_natCast, hz', sum_const, card_range, nsmul_eq_mul] using ha.symm

end ScottishTwenty.Envelope
end
