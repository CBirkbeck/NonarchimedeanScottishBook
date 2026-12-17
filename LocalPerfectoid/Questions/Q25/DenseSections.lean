module

public import LocalPerfectoid.Questions.Q25.TildeCriterion

/-! # Testing perfectoidness on a dense set of sections -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    {p : ℕ} [hp : Fact p.Prime] {D : Set B}

local notation "S" => powerBoundedSubring B

omit [CompleteSpace B] [IsUniformAddGroup B] [T2Space B] in
lemma close_section (hD : Dense D) (v : S) (hv : IsUnit (v : B)) (x : S) :
    ∃ y : S, (y : B) ∈ D ∧ v ∣ x - y := by
  let u := (↑hv.unit⁻¹ : B)
  have hu : v.val * u = 1 := hv.mul_val_inv
  let W := {b : B | u * (x.val - b) ∈ (S)}
  have ho : IsOpen W := (isOpen_powerBoundedSubring B).preimage
    (show Continuous (fun b ↦ u * (x.val - b)) by fun_prop)
  have hx : x.val ∈ W := by simp [W]
  obtain ⟨b, hb', hb⟩ := hD.exists_mem_open ho ⟨_, hx⟩
  have h : v.val * (u * (x.val - b)) = x.val - b := by rw [← mul_assoc, hu, one_mul]
  have hmem : b ∈ (S) := by
    have ht : x.val - b ∈ (S) := h ▸ (S).mul_mem v.property hb
    simpa using (S).sub_mem x.property ht
  exact ⟨⟨b, hmem⟩, hb', ⟨u * (x.val - b), hb⟩, Subtype.ext h.symm⟩

omit [CompleteSpace B] [IsUniformAddGroup B] [T2Space B] in
theorem uniform_dense (hD : Dense D) :
    IsUniform B ↔ IsBounded {x ∈ D | IsPowerBounded x} := by
  rw [isUniform_iff_isBounded_powerBoundedSubring]
  refine ⟨fun h ↦ h.subset (fun _ hx ↦ mem_powerBoundedSubring.mpr hx.2),
    fun h ↦ h.closure.subset ?_⟩
  intro x hx
  rw [mem_closure_iff]
  intro U hU hxU
  obtain ⟨y, hy, hyU, hy'⟩ := hD.exists_mem_open
    (hU.inter (isOpen_powerBoundedSubring B)) ⟨x, hxU, hx⟩
  exact ⟨y, hyU, hy, mem_powerBoundedSubring.mp hy'⟩

omit [T2Space B] [CompleteSpace B] [IsUniformAddGroup B] in
lemma lattice_dvd_iff (d z : S) :
    d ∣ z ↔ ∃ c : B, IsPowerBounded c ∧ z.val = d.val * c := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨_, mem_powerBoundedSubring.mp c.property, rfl⟩
  rintro ⟨c, hc, he⟩
  exact ⟨⟨c, mem_powerBoundedSubring.mpr hc⟩, Subtype.ext he⟩

lemma section_parameter (hD : Dense D) (u : S) (hu : IsPseudoUniformizer u.val) :
    ∃ v : S, v.val ∈ D ∧ IsPseudoUniformizer v.val ∧ v ∣ u := by
  have : CompleteSpace (S) :=
    ((S).toAddSubgroup.isClosed_of_isOpen (isOpen_powerBoundedSubring B)).completeSpace_coe
  obtain ⟨v, hv, c, hc⟩ := close_section hD (u ^ 2)
    (by rw [Subring.coe_pow]; exact hu.isUnit.pow _) u
  have hn : IsTopologicallyNilpotent (c * u) := by
    rw [IsTopologicallyNilpotent, IsInducing.subtypeVal.tendsto_nhds_iff]
    exact (mem_powerBoundedSubring.mp c.property).isTopologicallyNilpotent_mul
      hu.isTopologicallyNilpotent
  have he : v = (1 - c * u) * u := by linear_combination -hc
  have hi := hn.isUnit_one_sub
  refine ⟨v, hv, ?_, ?_⟩
  · rw [he, Subring.coe_mul]
    exact isPseudoUniformizer_iff.mpr ⟨(hi.map (S).subtype).mul hu.isUnit,
      (mem_powerBoundedSubring.mp (1 - c * u).property).isTopologicallyNilpotent_mul
        hu.isTopologicallyNilpotent⟩
  rw [he]
  simpa only [one_mul] using mul_dvd_mul (hi.dvd (a := (1 : S))) (dvd_refl u)

end ScottishTwentyFive.Eventual.Rigid
end
