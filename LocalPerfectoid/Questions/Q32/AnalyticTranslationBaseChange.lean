module

public import LocalPerfectoid.Questions.Q32.AnalyticTranslationDisc
public import TauCeti.RingTheory.Huber.TensorProduct.Completion

/-!
# Sheafiness of completed base change for split Frobenius

Over a perfect Tate ring, continuous splittings of Frobenius on two
algebras give such a splitting on their algebraic tensor product with
Huber's tensor topology. Consequently the completed tensor product is sheafy.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.ScottishBook.Cartier

open TensorProduct Algebra.TensorProduct UniformSpace Topology Filter TauCeti.Huber

variable {p : ℕ} [Fact p.Prime] (K : Type*) [CommRing K] [CharP K p] [PerfectRing K p]
    {A B : Type*} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [TopologicalSpace A] [TopologicalSpace B]
    (F : Cartier p A) (G : Cartier p B)

/-- The inverse Frobenius on the scalar ring twists both maps equally. -/
def semilinear : A →ₛₗ[(frobeniusEquiv K p).symm.toRingHom] A where
  toFun := F.op
  map_add' := map_add F.op
  map_smul' x a := by
    let t := (frobeniusEquiv K p).symm x
    have hx : t ^ p = x := (frobeniusEquiv K p).apply_symm_apply _
    change F.op (x • a) = t • F.op a
    rw [Algebra.smul_def, Algebra.smul_def]
    conv_lhs => rw [← hx, map_pow, F.linear]

def tensorOp : (A ⊗[K] B) →+ (A ⊗[K] B) :=
  (TensorProduct.map (F.semilinear K) (G.semilinear K)).toAddMonoidHom

theorem tensorOp_tmul (a : A) (b : B) :
    F.tensorOp K G (a ⊗ₜ[K] b) = F.op a ⊗ₜ[K] G.op b := rfl

theorem tensorOp_one : F.tensorOp K G 1 = 1 := by
  rw [one_def, tensorOp_tmul, F.one, G.one]

theorem tensorOp_linear (x y : A ⊗[K] B) :
    F.tensorOp K G (x ^ p * y) = x * F.tensorOp K G y := by
  rcases subsingleton_or_nontrivial (A ⊗[K] B) with h | h
  · exact Subsingleton.elim _ _
  have : CharP (A ⊗[K] B) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (algebraMap K (A ⊗[K] B)), CharP.cast_eq_zero K p, map_zero])
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | tmul c d => rw [tmul_pow, tmul_mul_tmul, tensorOp_tmul, F.linear, G.linear, tensorOp_tmul,
        tmul_mul_tmul]
    | add z w hz hw => rw [mul_add, map_add, hz, hw, map_add, mul_add]
  | add a b ha hb => rw [add_pow_char, add_mul, map_add, ha, hb, add_mul]

variable [TopologicalSpace K] [IsTopologicalRing K] [IsTateRing K]
    [IsTopologicalRing A] [IsTopologicalRing B]
    [IsAdicHom (algebraMap K A)] [IsAdicHom (algebraMap K B)]

omit [Fact p.Prime] in
private theorem small_coeff [IsTateRing A] (P : PairOfDefinition A)
    {U : Set A} (hU : U ∈ 𝓝 (0:A)) :
    ∃ a : A, IsUnit a ∧ ∀ x ∈ P.ringOfDefinition, F.op (a * x) ∈ U := by
  obtain ⟨π,hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have he : F.op ⁻¹' U ∈ 𝓝 0 := F.cont.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  obtain ⟨m,hm⟩ := P.isBounded_ringOfDefinition.exists_pow_mul_subset hπ.isTopologicallyNilpotent he
  exact ⟨π^m,hπ.isUnit.pow _,fun _ hx => hm (Set.mul_mem_mul rfl hx)⟩

omit [IsTateRing K] in
theorem continuous_tensorOp [IsTateRing A] [IsTateRing B] :
    letI := tensorTopology K A B
    Continuous (F.tensorOp K G) := by
  let _ := tensorTopology K A B
  have _ := isTopologicalRing_tensorTopology K A B
  have _ := isHuberRing_tensorTopology K A B
  have hl := isAdicHom_includeLeft_tensorTopology K A B
  have hr := isAdicHom_includeRight_tensorTopology K A B
  have hc : Continuous (fun ab : A × B => ab.1 ⊗ₜ[K] ab.2) := by
    have h : Continuous (fun z : A × B =>
        (includeLeftRingHom : A →+* A ⊗[K] B) z.1 * (includeRight : B →ₐ[K] A ⊗[K] B) z.2) :=
      (hl.continuous.comp continuous_fst).mul (hr.continuous.comp continuous_snd)
    simpa only [includeLeftRingHom_apply, includeRight_apply, tmul_mul_tmul, mul_one, one_mul] using h
  let D := (TensorDatum.nonempty K A B).some
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, tendsto_def]
  intro W hW
  obtain ⟨H,hH⟩ := NonarchimedeanAddGroup.is_nonarchimedean W hW
  have hv : (fun ab : A × B => ab.1 ⊗ₜ[K] ab.2) ⁻¹' H ∈ 𝓝 ((0:A),(0:B)) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using H.isOpen.mem_nhds H.zero_mem)
  rw [nhds_prod_eq] at hv
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp hv
  obtain ⟨a,ha,hfa⟩ := F.small_coeff D.left hU
  obtain ⟨b,hb,hgb⟩ := G.small_coeff D.right hV
  have hu : IsUnit (a ⊗ₜ[K] b) := by
    simpa using (ha.map (includeLeftRingHom : A →+* A ⊗[K] B)).mul
      (hb.map (includeRight : B →ₐ[K] A ⊗[K] B).toRingHom)
  let L := (F.tensorOp K G).comp (AddMonoidHom.mulLeft (a ⊗ₜ[K] b))
  have hsub : D.ringOfDefinition.toAddSubgroup ≤ H.toAddSubgroup.comap L := by
    apply (D.ringOfDefinition_le_addSubgroup_iff _).mpr
    intro x hx y hy
    change F.tensorOp K G ((a ⊗ₜ[K] b) * (x ⊗ₜ[K] y)) ∈ H
    rw [tmul_mul_tmul, tensorOp_tmul]
    exact hUV (Set.mk_mem_prod (hfa x hx) (hgb y hy))
  have ho : IsOpen (D.ringOfDefinition : Set (A ⊗[K] B)) := by
    change @IsOpen _ (tensorTopology K A B) _
    rw [tensorTopology_eq _ _ _ D]
    exact D.isOpen_ringOfDefinition
  have ht : Tendsto (fun x : A ⊗[K] B => (hu.unit⁻¹ : (A ⊗[K] B)ˣ).val * x) (𝓝 0) (𝓝 0) := by
    simpa only [Pi.mul_apply, id_eq, mul_zero] using! (continuous_const.mul continuous_id :
      Continuous (fun x : A ⊗[K] B => (hu.unit⁻¹ : (A ⊗[K] B)ˣ).val * x)).tendsto 0
  refine mem_of_superset (ht (ho.mem_nhds D.ringOfDefinition.zero_mem)) fun z hz => hH ?_
  have h : F.tensorOp K G ((a ⊗ₜ[K] b) * ((hu.unit⁻¹ : (A ⊗[K] B)ˣ).val * z)) ∈ H := hsub hz
  rw [← mul_assoc, hu.mul_val_inv, one_mul] at h
  exact h

omit [IsTateRing K] in
include F G in
theorem completedTensor_sheafy [IsTateRing A] [IsTateRing B] :
    IsSheafyRing (CompletedTensor K A B) := by
  let _ := tensorTopology K A B
  have _ := isTopologicalRing_tensorTopology K A B
  have _ := isHuberRing_tensorTopology K A B
  have _ := IsTateRing.of_continuous (isAdicHom_includeLeft_tensorTopology K A B).continuous
  let _ := IsTopologicalAddGroup.rightUniformSpace (A ⊗[K] B)
  have : IsUniformAddGroup (A ⊗[K] B) := isUniformAddGroup_of_addCommGroup
  let C : Cartier p (A ⊗[K] B) := {
    op := F.tensorOp K G
    cont := F.continuous_tensorOp K G
    one := F.tensorOp_one K G
    linear := F.tensorOp_linear K G }
  have := C.stablyUniform
  have he := (CompletedTensor.equivCompletion K A B).toEquiv.isHomeomorph_iff.mp
    (CompletedTensor.isHomeomorph_equivCompletion K A B)
  exact (isSheafyRing_iff_of_ringEquiv _ he.1 he.2).mpr
    (isSheafyRing_completion_iff.mpr isSheafyRing_of_isStablyUniform)

end LocalPerfectoid.ScottishBook.Cartier

namespace LocalPerfectoid.ScottishBook.Cartier

open TauCeti.Huber

/-- The canonical splitting on a perfect Tate ring. It is continuous by the
open mapping theorem, without any power-multiplicativity assumption. -/
def ofPerfect (A : Type*) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [CompleteSpace A] [T2Space A] [IsTateRing A]
    (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p] : Cartier p A where
  op := (frobeniusEquiv A p).symm.toRingHom.toAddMonoidHom
  cont := (frobeniusEquiv A p).toEquiv.continuous_symm_iff.mpr (isOpenMap_frobenius p)
  one := map_one (frobeniusEquiv A p).symm
  linear x y := by
    change (frobeniusEquiv A p).symm (frobeniusEquiv A p x * y) =
      x * (frobeniusEquiv A p).symm y
    rw [map_mul, RingEquiv.symm_apply_apply]

end LocalPerfectoid.ScottishBook.Cartier
