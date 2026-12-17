module
public import LocalPerfectoid.Questions.Q25.MatrixSplit
public import TauCeti.RingTheory.Patching.FiniteProjective

/-! # Comparison surjectivity for finite modules on strict cuts -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Descent
open TauCeti TauCeti.Huber Filter Topology ScottishNine.Laurent TensorProduct

private theorem generators (B X : Type) [CommRing B] [AddCommGroup X]
    [Module B X] [Module.Finite B X] :
    ∃ (n : ℕ) (x : Fin n → X), ∀ z : X, ∃ c : Fin n → B, (∑ i, c i • x i) = z := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' B X
  refine ⟨n, fun i ↦ f (Pi.single i 1), fun z ↦ ?_⟩
  obtain ⟨c, rfl⟩ := hf z
  refine ⟨c, ?_⟩
  have he : ∑ i, c i • Pi.single i (1 : B) = c := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  simp only [← map_smul, ← map_sum, he]

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A C] [Algebra B D] [Algebra C D]
    {ι : Type} [Fintype ι]

private theorem expand (Z : PatchingData A B C D) {x : ι → Z.left}
    (hx : ∀ z, ∃ c : ι → B, (∑ i, c i • x i) = z)
    (t : D ⊗[C] Z.right) :
    ∃ c : ι → D, ∑ i, c i • Z.transition (1 ⊗ₜ x i) = t := by
  obtain ⟨t, rfl⟩ := Z.transition.surjective t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨v, hv⟩ := hb
    exact ⟨u + v, by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hu, hv, map_add]⟩
  | tmul d z =>
    obtain ⟨u, rfl⟩ := hx z
    refine ⟨fun i ↦ d * algebraMap B D (u i), ?_⟩
    rw [tmul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_smul, ← smul_tmul, Algebra.smul_def, mul_comm]
    rw [smul_tmul', smul_eq_mul, mul_one]

private theorem span_matrix {X : Type} [AddCommGroup X] [Module B X] [DecidableEq ι]
    (S : Submodule B X) (x : ι → X) (L : Matrix ι ι B) (hL : IsUnit (1 + L))
    (h : ∀ i, x i + ∑ j, L i j • x j ∈ S) (i : ι) : x i ∈ S := by
  obtain ⟨M, hM⟩ := hL.exists_left_inv
  have hm : ∑ j, M i j • (∑ k, (1 + L) j k • x k) = x i := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, hM, Matrix.one_apply, ite_smul,
      one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← hm]
  refine S.sum_mem fun j _ ↦ S.smul_mem _ ?_
  simpa only [Matrix.add_apply, Matrix.one_apply, add_smul, Finset.sum_add_distrib, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h j

private theorem match_steps {X : Type} [AddCommGroup X] [Module D X]
    (x y : ι → X) (E L R : Matrix ι ι D) (hy : ∀ i, y i = x i + ∑ j, E i j • x j)
    (h : ∀ i j, L i j - R i j = E i j + ∑ k, R i k * E k j)
    (i : ι) :
    x i + ∑ j, L i j • x j = y i + ∑ j, R i j • y j := by
  have hl (j) : L i j = E i j + (R i j + ∑ k, R i k * E k j) := by
    rw [sub_eq_iff_eq_add.mp (h i j)]
    abel
  simp only [hl, hy, add_smul, Finset.sum_add_distrib, Finset.sum_smul, smul_add, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm (f := fun j k ↦ (R i k * E k j) • x j)]
  abel

section Approximation
variable [TopologicalSpace D] [IsTopologicalRing D]

private theorem approximate (Z : PatchingData A B C D)
    (hd : DenseRange (algebraMap C D)) (V : OpenAddSubgroup D)
    {x : ι → Z.left} (hx : ∀ z, ∃ c : ι → B, (∑ i, c i • x i) = z)
    (t : D ⊗[C] Z.right) :
    ∃ (y : Z.right) (E : ι → D), (∀ j, E j ∈ V) ∧
      (1 : D) ⊗ₜ[C] y = t + ∑ j, E j • Z.transition (1 ⊗ₜ x j) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb =>
    obtain ⟨y, u, hu, eu⟩ := ha
    obtain ⟨z, v, hv, ev⟩ := hb
    refine ⟨y + z, u + v, fun i ↦ V.add_mem (hu i) (hv i), ?_⟩
    simp only [tmul_add, eu, ev, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  | tmul d z =>
    obtain ⟨c, hc⟩ := expand Z hx (1 ⊗ₜ z)
    have he : ∀ᶠ a : D in 𝓝 d, ∀ i, (a - d) * c i ∈ V := by
      refine eventually_all.mpr fun i ↦ ?_
      apply (V.isOpen.preimage ((continuous_id.sub continuous_const).mul continuous_const)).mem_nhds
      simp
    obtain ⟨_, hb, ⟨b, rfl⟩⟩ := mem_closure_iff_nhds.mp (hd d) _ he
    refine ⟨b • z, fun i ↦ (algebraMap C D b - d) * c i, hb, ?_⟩
    simp only [mul_smul, ← Finset.smul_sum, hc, ← smul_tmul, Algebra.smul_def, mul_one]
    rw [sub_smul, smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    abel
end Approximation

variable [Algebra A D] [IsScalarTower A B D] [IsScalarTower A C D]

omit [Algebra A D] [IsScalarTower A B D] [IsScalarTower A C D] in
theorem exactSquare (h : ScottishThirty.Patching.Cut (algebraMap A B) (algebraMap A C)
    (algebraMap B D) (algebraMap C D)) : ExactSquare A B C D where
  injective _ _ e := h.sep _ _ (congrArg Prod.fst e) (congrArg Prod.snd e)
  exact := by
    rintro ⟨b, c⟩
    rw [sub_eq_zero]
    constructor
    · intro hb
      obtain ⟨a, ha, ha'⟩ := h.glue b c hb
      exact ⟨a, Prod.ext ha ha'⟩
    · rintro ⟨a, e⟩
      rw [← e]
      exact h.comm a
  surjective z := by
    obtain ⟨b, c, hz⟩ := h.diff z
    exact ⟨(b, c), hz⟩

private theorem compatible (Z : PatchingData A B C D)
    (x : ι → Z.left) (y : ι → Z.right) (E : Matrix ι ι D)
    (hy : ∀ i, (1 : D) ⊗ₜ[C] y i = Z.transition (1 ⊗ₜ x i) +
      ∑ j, E i j • Z.transition (1 ⊗ₜ x j))
    (L : Matrix ι ι B) (R : Matrix ι ι C)
    (h : ∀ i j, algebraMap B D (L i j) - algebraMap C D (R i j) =
      E i j + ∑ k, algebraMap C D (R i k) * E k j) (i : ι) :
    x i + ∑ j, L i j • x j ∈ LinearMap.range Z.compareLeft := by
  have e : (x i + ∑ j, L i j • x j, y i + ∑ j, R i j • y j) ∈ Z.sections := by
    rw [Z.mem_sections_iff]
    have he := match_steps (fun i ↦ Z.transition (1 ⊗ₜ x i)) (fun i ↦ (1 : D) ⊗ₜ[C] y i)
      E (L.map (algebraMap B D)) (R.map (algebraMap C D)) hy h i
    simpa only [tmul_add, tmul_sum, map_add, map_sum, Matrix.map_apply,
      ← map_smul, ← smul_tmul, Algebra.smul_def, smul_tmul', smul_eq_mul, mul_one, show ∀ a,
      algebraMap D D a = a from fun _ ↦ rfl] using he
  exact ⟨(1 : B) ⊗ₜ[A] (⟨_, e⟩ : Z.sections), by rw [Z.compareLeft_tmul, one_smul]⟩

variable [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsTateRing B] [CompleteSpace B] [T2Space B]
  [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
  [IsTateRing C] [CompleteSpace C]
  [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D] [T2Space D]
  (H : StrictCut (algebraMap A B) (algebraMap A C) (algebraMap B D) (algebraMap C D))
  (hd : DenseRange (algebraMap C D))

include H hd

/-- For a strict cut with right map dense, finite generation on
the left alone implies that both comparison maps are surjective. -/
theorem comparison_surj (Z : PatchingData A B C D) [Module.Finite B Z.left] :
    Function.Surjective Z.compareLeft ∧ Function.Surjective Z.compareRight := by
  obtain ⟨n, x, hx⟩ := generators B Z.left
  obtain ⟨u, hu⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨V, hV, hmat⟩ := matrix_split (Fin n) H.cp H.cq H.open_diff (hu.map H.cl)
    (hu.map H.cr) (H.comm u)
  obtain ⟨U, hU⟩ := NonarchimedeanAddGroup.is_nonarchimedean V hV
  choose y E hE hy using fun i ↦ approximate Z hd U hx (Z.transition (1 ⊗ₜ x i))
  obtain ⟨L, R, hL, h⟩ := hmat (Matrix.of E) (fun i j ↦ hU (hE i j))
  have he := span_matrix _ x L hL (compatible Z x y (Matrix.of E) hy L R h)
  have hs : Function.Surjective Z.compareLeft := by
    intro z
    obtain ⟨c, rfl⟩ := hx z
    exact (LinearMap.range Z.compareLeft).sum_mem fun i _ ↦
      (LinearMap.range Z.compareLeft).smul_mem _ (he i)
  exact ⟨hs, (exactSquare H.toCut).surjective_compareRight hs⟩

theorem patching : UniversalPatching A B C D :=
  universalPatching_iff.mpr fun Z _ _ _ _ ↦ (comparison_surj H hd Z).1

end ScottishTwentyFive.Eventual.Descent
end
