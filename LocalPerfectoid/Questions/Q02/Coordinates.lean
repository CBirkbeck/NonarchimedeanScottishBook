module

public import LocalPerfectoid.Questions.Q02.GaussCharts

/-!
# Coefficient projections on the completed monomial charts

Construct coefficients first on the finite polynomial subring. Its inclusion
in the closed chart is isometric with dense range, so the coefficient
functional extends uniquely to the completion, still with bound one.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Toric
open LocalPerfectoid.Sparse AddMonoidAlgebra

variable {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
    (e : GaussMap K M F) (S : AddSubmonoid M)

theorem emb_inj : Function.Injective e.emb := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  ext m
  have h := e.coeff_le f m
  rw [hf, norm_zero] at h
  exact norm_le_zero_iff.mp h

theorem finite_scalar (a : K) : e.C a ∈ finite e S := by
  apply Subring.mem_map.mpr
  refine ⟨single 0 a, ?_, rfl⟩
  intro i hi
  rw [coeff_single, Finsupp.single_apply] at hi
  split at hi
  · subst i; exact S.zero_mem
  · contradiction

abbrev finiteAlg : NormedAlgebra K (finite e S) :=
  letI := (e.C.codRestrict _ (finite_scalar e S)).toAlgebra
  { norm_smul_le := fun a x ↦ by
      change ‖e.C a * x.val‖ ≤ ‖a‖ * ‖x.val‖
      rw [norm_mul, e.norm_C] }

theorem representative (x : finite e S) :
    ∃ f ∈ poly K S, e.emb f = x.val := Subring.mem_map.mp x.property

def repr (x : finite e S) : AddMonoidAlgebra K M := (representative e S x).choose

theorem repr_emb (x : finite e S) : e.emb (repr e S x) = x.val :=
  (representative e S x).choose_spec.2

theorem repr_le (m : M) (x : finite e S) : ‖(repr e S x).coeff m‖ ≤ ‖x‖ :=
  (e.coeff_le _ _).trans_eq (congrArg norm (repr_emb e S x))

def readFinite (m : M) : letI := finiteAlg e S; finite e S →L[K] K := by
  let := finiteAlg e S
  let L : finite e S →ₗ[K] K :=
    { toFun := fun x ↦ (repr e S x).coeff m
      map_add' := fun x y ↦ by
        have he : repr e S (x + y) = repr e S x + repr e S y := by
          apply emb_inj e
          rw [repr_emb, map_add, repr_emb, repr_emb]; rfl
        rw [he, coeff_add, Finsupp.add_apply]
      map_smul' := fun a x ↦ by
        have he : repr e S (a • x) = single 0 a * repr e S x := by
          apply emb_inj e
          rw [repr_emb, map_mul, repr_emb]; rfl
        rw [he, coeff_single_zero_mul]
        rfl }
  exact L.mkContinuous 1 (fun x ↦ by rw [one_mul]; exact repr_le e S _ _)

def includeFinite : letI := finiteAlg e S; letI := alg e S
    finite e S →L[K] chart e S := by
  let := finiteAlg e S
  let := alg e S
  let i := Subring.inclusion (finite e S).le_topologicalClosure
  exact { toFun := i, map_add' := map_add i, map_smul' := fun _ _ ↦ rfl,
          cont := (show Isometry i from fun _ _ ↦ rfl).continuous }

theorem dense_include : DenseRange (includeFinite e S) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y, hy, h⟩ := Metric.mem_closure_iff.mp
    (show x.val ∈ closure (finite e S : Set F) from x.property) ε hε
  exact ⟨_, ⟨⟨y, hy⟩, rfl⟩, h⟩

variable [CompleteSpace K]

def read (m : M) : letI := alg e S; chart e S →L[K] K :=
  letI := finiteAlg e S
  letI := alg e S
  (readFinite e S m).extend (includeFinite e S)

theorem read_include (m : M) (x : finite e S) :
    read e S m (includeFinite e S x) = (repr e S x).coeff m :=
  letI := finiteAlg e S
  letI := alg e S
  (readFinite e S m).extend_eq (dense_include e S)
    (show Isometry (includeFinite e S) from fun _ _ ↦ rfl).isUniformInducing x

theorem read_le (m : M) (x : chart e S) : ‖read e S m x‖ ≤ ‖x‖ := by
  let := alg e S
  refine (dense_include e S).induction_on x
    (isClosed_le (read e S m).continuous.norm continuous_norm) ?_
  intro y
  rw [read_include]
  exact repr_le e S m y

theorem read_monomial (m : M) (i : S) :
    read e S m (monomial e S i) = if i.val = m then 1 else 0 := by
  have hx : e.X i.val ∈ finite e S := by
    apply Subring.mem_map.mpr
    refine ⟨single i.val 1, ?_, rfl⟩
    intro j hj
    rw [coeff_single, Finsupp.single_apply] at hj
    split at hj
    · subst j; exact i.property
    · contradiction
  let y : finite e S := ⟨_, hx⟩
  have he : repr e S y = single i.val 1 := emb_inj e (repr_emb e S y)
  change read e S m (includeFinite e S y) = _
  rw [read_include, he, coeff_single, Finsupp.single_apply]

end ScottishBook.Question02.Toric
end
end
