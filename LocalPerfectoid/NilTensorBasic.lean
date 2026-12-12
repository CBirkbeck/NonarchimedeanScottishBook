module
public import TauCeti.RingTheory.Huber.TensorProduct.Completion

/-!
# Continuous linear and algebra maps on Huber completed tensors

A continuous linear map of Tate algebras induces a continuous additive
map on completed tensors. On pure tensors it acts in the right factor.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.NilTensor

open UniformSpace Topology Filter TauCeti.Huber TensorProduct Algebra.TensorProduct
open TauCeti.Huber.CompletedTensor

variable (K A : Type*) {B C : Type*} [CommRing K] [CommRing A] [CommRing B] [CommRing C]
    [Algebra K A] [Algebra K B] [Algebra K C]

def algAdd (f : B →ₗ[K] C) : A ⊗[K] B →+ A ⊗[K] C :=
  (TensorProduct.map (LinearMap.id : A →ₗ[K] A) f).toAddMonoidHom

theorem algAdd_tmul (f : B →ₗ[K] C) (a : A) (b : B) :
    algAdd K A f (a ⊗ₜ[K] b) = a ⊗ₜ[K] f b := rfl

variable [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [IsTopologicalRing K] [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C]
    [IsAdicHom (algebraMap K A)] [IsAdicHom (algebraMap K B)] [IsAdicHom (algebraMap K C)]

private theorem small [IsTateRing A] (P : PairOfDefinition A)
    {U : Set A} (hU : U ∈ 𝓝 (0:A)) :
    ∃ a : A, IsUnit a ∧ ∀ x ∈ P.ringOfDefinition, a * x ∈ U := by
  obtain ⟨π,hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨m,hm⟩ := P.isBounded_ringOfDefinition.exists_pow_mul_subset hπ.isTopologicallyNilpotent hU
  exact ⟨π^m,hπ.isUnit.pow _,fun _ hx => hm (Set.mul_mem_mul rfl hx)⟩

variable [IsTateRing A] [IsTateRing B]

theorem continuous_algAdd (f : B →ₗ[K] C) (hf : Continuous f) :
    letI := tensorTopology K A B
    letI := tensorTopology K A C
    Continuous (algAdd K A f) := by
  let _ := tensorTopology K A B
  let _ := tensorTopology K A C
  have _ := isTopologicalRing_tensorTopology K A B
  have _ := isTopologicalRing_tensorTopology K A C
  have _ := isHuberRing_tensorTopology K A C
  have hl := isAdicHom_includeLeft_tensorTopology K A C
  have hr := isAdicHom_includeRight_tensorTopology K A C
  have hc : Continuous (fun ab : A × C => ab.1 ⊗ₜ[K] ab.2) := by
    have h : Continuous (fun z : A × C =>
        (includeLeftRingHom : A →+* A ⊗[K] C) z.1 * (includeRight : C →ₐ[K] A ⊗[K] C) z.2) :=
      (hl.continuous.comp continuous_fst).mul (hr.continuous.comp continuous_snd)
    simpa only [includeLeftRingHom_apply, includeRight_apply, tmul_mul_tmul, mul_one, one_mul] using h
  let D := (TensorDatum.nonempty K A B).some
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, tendsto_def]
  intro W hW
  obtain ⟨H,hH⟩ := NonarchimedeanAddGroup.is_nonarchimedean W hW
  have hv : (fun ab : A × C => ab.1 ⊗ₜ[K] ab.2) ⁻¹' H ∈ 𝓝 ((0:A),(0:C)) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using H.isOpen.mem_nhds H.zero_mem)
  rw [nhds_prod_eq] at hv
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp hv
  obtain ⟨a,ha,hfa⟩ := small A D.left hU
  obtain ⟨b,hb,hgb⟩ := small B D.right (show f ⁻¹' V ∈ 𝓝 (0:B) from
    hf.continuousAt.preimage_mem_nhds (by rwa [map_zero]))
  have hu : IsUnit (a ⊗ₜ[K] b) := by
    simpa using (ha.map (includeLeftRingHom : A →+* A ⊗[K] B)).mul
      (hb.map (includeRight : B →ₐ[K] A ⊗[K] B).toRingHom)
  let L := (algAdd K A f).comp (AddMonoidHom.mulLeft (a ⊗ₜ[K] b))
  have hsub : D.ringOfDefinition.toAddSubgroup ≤ H.toAddSubgroup.comap L := by
    apply (D.ringOfDefinition_le_addSubgroup_iff _).mpr
    intro x hx y hy
    change algAdd K A f ((a ⊗ₜ[K] b) * (x ⊗ₜ[K] y)) ∈ H
    rw [tmul_mul_tmul, algAdd_tmul]
    exact hUV (Set.mk_mem_prod (hfa x hx) (show f (b*y) ∈ V from hgb y hy))
  have ho : IsOpen (D.ringOfDefinition : Set (A ⊗[K] B)) := by
    change @IsOpen _ (tensorTopology K A B) _
    rw [tensorTopology_eq _ _ _ D]
    exact D.isOpen_ringOfDefinition
  have ht : Tendsto (fun x : A ⊗[K] B => (hu.unit⁻¹ : (A ⊗[K] B)ˣ).val * x) (𝓝 0) (𝓝 0) := by
    simpa only [Pi.mul_apply, id_eq, mul_zero] using! (continuous_const.mul continuous_id :
      Continuous (fun x : A ⊗[K] B => (hu.unit⁻¹ : (A ⊗[K] B)ˣ).val * x)).tendsto 0
  refine mem_of_superset (ht (ho.mem_nhds D.ringOfDefinition.zero_mem)) fun z hz => hH ?_
  have h : algAdd K A f ((a ⊗ₜ[K] b) * ((hu.unit⁻¹ : (A ⊗[K] B)ˣ).val * z)) ∈ H := hsub hz
  rw [← mul_assoc, hu.mul_val_inv, one_mul] at h
  exact h

/-- A continuous linear map acts in the right factor after completion. -/
theorem exists_addLift (f : B →ₗ[K] C) (hf : Continuous f) :
    ∃ F : CompletedTensor K A B →+ CompletedTensor K A C, Continuous F ∧
      ∀ a b, F (inl K A B a * inr K A B b) = inl K A C a * inr K A C (f b) := by
  let _ := tensorTopology K A B
  let _ := tensorTopology K A C
  have _ := isTopologicalRing_tensorTopology K A B
  have _ := isTopologicalRing_tensorTopology K A C
  let _ := IsTopologicalAddGroup.rightUniformSpace (A ⊗[K] B)
  let _ := IsTopologicalAddGroup.rightUniformSpace (A ⊗[K] C)
  have : IsUniformAddGroup (A ⊗[K] B) := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup (A ⊗[K] C) := isUniformAddGroup_of_addCommGroup
  have h := continuous_algAdd K A f hf
  let E := equivCompletion K A B
  let F := equivCompletion K A C
  have hE := E.toEquiv.isHomeomorph_iff.mp (isHomeomorph_equivCompletion K A B)
  have hF := F.toEquiv.isHomeomorph_iff.mp (isHomeomorph_equivCompletion K A C)
  refine ⟨F.symm.toAddMonoidHom.comp (((algAdd K A f).completion h).comp E.toAddMonoidHom),
    hF.2.comp (((algAdd K A f).continuous_completion h).comp hE.1), ?_⟩
  intro a b
  rw [← toCompletion_tmul, ← toCompletion_tmul]
  change F.symm ((algAdd K A f).completion h (E _)) = _
  apply F.injective
  rw [F.apply_symm_apply, equivCompletion_toCompletion, equivCompletion_toCompletion]
  exact (algAdd K A f).completion_coe h (a ⊗ₜ[K] b)

omit [IsTateRing A] [IsTateRing B] in
/-- Functoriality under a continuous algebra homomorphism on the right. -/
theorem exists_ringLift (f : B →+* C) (hf : Continuous f)
    (h : ∀ x, f (algebraMap K B x) = algebraMap K C x) :
    ∃ F : CompletedTensor K A B →+* CompletedTensor K A C, Continuous F ∧
      (∀ a, F (inl K A B a) = inl K A C a) ∧ (∀ b, F (inr K A B b) = inr K A C (f b)) := by
  have he : (inl K A C).comp (algebraMap K A) =
      ((inr K A C).comp f).comp (algebraMap K B) := by
    ext x
    simp [h]
  exact ⟨CompletedTensor.lift _ _ he (continuous_inl K A C) ((continuous_inr K A C).comp hf),
    continuous_lift _ _ _ _ _, lift_inl _ _ _ _ _, lift_inr _ _ _ _ _⟩

omit [IsTateRing A] [IsTateRing B] in
/-- Induction on the dense additive span of pure tensors. -/
theorem induction {P : CompletedTensor K A B → Prop}
    (hc : IsClosed {x | P x})
    (hp : ∀ a b, P (inl K A B a * inr K A B b))
    (ha : ∀ x y, P x → P y → P (x + y)) (z : CompletedTensor K A B) : P z := by
  refine closure_minimal (s := Set.range (toCompletion K A B)) ?_ hc
    ((denseRange_toCompletion K A B) z)
  rintro _ ⟨x,rfl⟩
  change P (toCompletion K A B x)
  induction x using TensorProduct.inductionOn with
  | tmul a b => rw [toCompletion_tmul]; exact hp _ _
  | add x y hx hy => rw [map_add]; exact ha _ _ hx hy

end LocalPerfectoid.ScottishBook.NilTensor
