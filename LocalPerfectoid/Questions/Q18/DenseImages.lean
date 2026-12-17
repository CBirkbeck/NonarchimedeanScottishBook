module
public import LocalPerfectoid.Questions.Q25.DenseFractions

/-! # A dense union of perfectoid images -/

@[expose] public section
noncomputable section
namespace ScottishEighteen

open TauCeti TauCeti.Huber TauCeti.Perfectoid LocalPerfectoid.Sparse
open ScottishTwentyFive.Eventual.Local

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (p : ℕ) [hp : Fact p.Prime]

local notation "T" => powerBoundedSubring B

/-- The continuous images of perfectoid rings may vary with the
approximant. No uniform bound on the preimages is necessary. -/
theorem dense_perfectoid_images [IsUniform B]
    (M : Set B) (hd : Dense M)
    (hM : ∀ y ∈ M, ∃ (E : Type) (_ : CommRing E) (_ : UniformSpace E)
      (_ : IsUniformAddGroup E) (_ : IsTopologicalRing E) (_ : IsTateRing E)
      (_ : CompleteSpace E) (_ : T2Space E) (_ : IsPerfectoidTateRing p E)
      (g : E →+* B), Continuous g ∧ y ∈ Set.range g) :
    IsPerfectoidTateRing p B := by
  obtain ⟨b, hb, _⟩ := hd.exists_mem_open isOpen_univ Set.univ_nonempty
  obtain ⟨A, _, _, _, _, _, _, _, hA, f, hf, _⟩ := hM b hb
  obtain ⟨π⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  let F := f.restrict (powerBoundedSubring A) (T) fun _ h ↦ mem_powerBoundedSubring.mpr
    ((mem_powerBoundedSubring.mp h).map_of_isTateRing hf.continuousAt)
  have hv : IsPseudoUniformizer (F (π.rootPB 1) : B) := by
    change IsPseudoUniformizer (f (π.rootPB 1))
    rw [π.coe_rootPB]
    exact (π.isPseudoUniformizer_root _).map hf
  have hdiv := map_dvd F (π.rootPB_pow_dvd 1)
  rw [map_natCast, map_pow] at hdiv
  apply IsPerfectoidTateRing.of_surjective (F (π.rootPB 1)) hv hdiv
  intro x
  let d := F (π.rootPB 1) ^ p
  have hu : IsUnit d.val := by unfold d; rw [Subring.coe_pow]; exact hv.isUnit.pow _
  let l := fun y : B ↦ (x.val - y) * (↑hu.unit⁻¹ : B)
  have hl : Continuous l := (continuous_const.sub continuous_id).mul continuous_const
  obtain ⟨y, hy, ha⟩ := hd.exists_mem_open ((isOpen_powerBoundedSubring B).preimage hl)
    ⟨x.val, by change l x.val ∈ T; unfold l; rw [sub_self, zero_mul]; exact zero_mem _⟩
  let t : T := ⟨l y, ha⟩
  have he : (x - d * t).val = y := by
    change x.val - d.val * ((x.val - y) * ↑hu.unit⁻¹) = y
    rw [mul_left_comm, hu.mul_val_inv, mul_one, sub_sub_cancel]
  obtain ⟨E, _, _, _, _, _, _, _, hE, g, hg, a, ha'⟩ := hM y hy
  obtain ⟨z, hz⟩ := bounded_fraction_root p g hg (x - d * t) a 1
    (by rw [map_one]; exact isUnit_one) (by rw [map_one, mul_one, he, ha'])
  refine ⟨z, ?_⟩
  rw [← sub_add_sub_cancel x (x - d * t) (z ^ p), sub_sub_cancel]
  exact dvd_add (dvd_mul_right _ _) (hdiv.trans hz)

end ScottishEighteen
end
