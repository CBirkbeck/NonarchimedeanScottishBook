module

public import LocalPerfectoid.Questions.Q30.PairResidue

/-!
# Density of the scalar words in the overlap

A finite string of contractive projections removes all summands
carrying nonempty root support. Applying it to the approximation
error as well keeps the original strict bound.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range.PairedLift
open Annulus Annulus.Paired Correction

variable {F : Type} [Field F] {u : ℝ}

private theorem kill_prod {A : Type} [CommRing A] (D : A →+ A)
    (hd : ∀ x y, D (x * y) = x * D y + y * D x)
    (E : Finset ℕ) (g : ℕ → A) (h : ∀ i ∈ E, D (g i) = 0) :
    D (∏ i ∈ E, g i) = 0 := by
  induction E using Finset.induction_on with
  | empty =>
    have he := hd 1 1
    simp only [one_mul] at he
    rw [Finset.prod_empty]
    exact add_left_cancel (show D 1 + D 1 = D 1 + 0 by rw [← he, add_zero])
  | insert i E hi ih =>
    rw [Finset.prod_insert hi, hd, ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)),
      h _ (Finset.mem_insert_self ..), mul_zero, mul_zero, add_zero]

theorem Basic.root {x : Residue F} (hx : Basic x) (i : ℕ) (u : ℝ) :
    rootOp u i (c u u x) = 0 := by
  obtain ⟨z, E, f, hz, rfl⟩ := hx
  rw [map_mul, rootOp_rule, rootOp_const u i z, hz.1, mul_zero, add_zero, map_prod]
  apply mul_eq_zero_of_right
  apply kill_prod _ (rootOp_rule u i)
  intro j _
  rw [Word.eval, map_list_prod (c u u), List.map_map]
  have h (l : List Letter) : rootOp u i (l.map (evenVars (F := F) u u j)).prod = 0 := by
    induction l with
    | nil => simpa only [List.map_nil, List.prod_nil, term_one] using rootOp_mono (F := F) u i 0
    | cons x l ih =>
      rw [List.map_cons, List.prod_cons, rootOp_rule, ih, evenVars, Function.comp_apply,
        partial_even, mul_zero, mul_zero, add_zero]
  exact h _

def dropRoot (u : ℝ) (i : ℕ) : Fibre F u →+ Fibre F u where
  toFun x := x - coord u u i * rootOp u i x
  map_zero' := by simp
  map_add' := by intro x y; rw [map_add, mul_add, add_sub_add_comm]

theorem dropRoot_bound (u : ℝ) (i : ℕ) (x : Fibre F u) : ‖dropRoot u i x‖ ≤ ‖x‖ := by
  have hc : ‖coord (F := F) u u i‖ ≤ 1 := const_le _
  have hb : ‖rootOp u i x‖ ≤ ‖x‖ := D_bound _ _ _ _ _
  exact norm_diff_le le_rfl ((norm_mul_le_of_le hc hb).trans (one_mul _).le)

theorem no_root {x : Residue F} (hx : Basic x) (u : ℝ) (e : Exp)
    (J : Finset ℕ) (i : ℕ) (h : i ∉ J) :
    rootOp u i (term e ((∏ j ∈ J, v j) * x)) = 0 := by
  rw [term_const, map_mul (c u u), map_prod (c u u), rootOp_rule, rootOp_mono, mul_zero, add_zero,
    rootOp_rule, hx.root, mul_zero, zero_add]
  refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ ?_)
  apply kill_prod _ (rootOp_rule u i)
  intro j hj
  exact (coord_root (F := F) u j i).trans
    (ite_eq_right (show i ≠ j from fun hji ↦ h (hji.symm ▸ hj)))

theorem dropRoot_kill {x : Residue F} (hx : Basic x) (u : ℝ) (e : Exp)
    (J : Finset ℕ) (i : ℕ) (hi : i ∈ J) :
    dropRoot u i (term e ((∏ j ∈ J, v j) * x)) = 0 := by
  let y : Fibre F u := term e ((∏ j ∈ J.erase i, v j) * x)
  have h : rootOp u i y = 0 := no_root hx u e _ _ (Finset.notMem_erase _ _)
  have he : (term e ((∏ j ∈ J, v j) * x) : Fibre F u) = coord u u i * y := by
    rw [← Finset.mul_prod_erase J v hi, mul_assoc, term_const]
    unfold y
    rw [term_const e ((∏ j ∈ J.erase i, v j) * x), map_mul (c u u)]
    exact mul_left_comm ..
  rw [he]
  change coord u u i * y - coord u u i * rootOp u i (coord u u i * y) = 0
  rw [rootOp_rule, coord_root, ite_eq_left rfl, h, mul_zero, zero_add, mul_one, sub_self]

def project (F : Type) [Field F] (u : ℝ) : List ℕ → Fibre F u →+ Fibre F u
  | [] => AddMonoidHom.id _
  | i::L => (project F u L).comp (dropRoot u i)

theorem project_bound (x : Fibre F u) (L : List ℕ) : ‖project F u L x‖ ≤ ‖x‖ := by
  induction L generalizing x with
  | nil => exact le_rfl
  | cons i L ih => exact (ih _).trans (dropRoot_bound u i x)

theorem project_fixed (L : List ℕ) {x : Fibre F u} (h : ∀ i, rootOp u i x = 0) :
    project F u L x = x := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have h' : dropRoot u i x = x := by simp [dropRoot, h]
    rw [project, AddMonoidHom.comp_apply, h', ih]

def terms (F : Type) [Field F] (u : ℝ) : Set (Fibre F u) :=
  {x | ∃ (e : Exp) (z : Residue F), Basic z ∧ term e z = x}

theorem project_mem {x : Residue F} (hx : Basic x) (u : ℝ) (e : Exp)
    (J : Finset ℕ) (L : List ℕ) (h : ∀ i ∈ J, i ∈ L) :
    project F u L (term e ((∏ j ∈ J, v j) * x)) ∈ terms F u := by
  induction L with
  | nil =>
    have hJ : J = ∅ := Finset.eq_empty_of_forall_notMem fun i hi ↦ by simpa using h i hi
    rw [hJ, Finset.prod_empty, one_mul]
    exact ⟨e, x, hx, rfl⟩
  | cons i L ih =>
    rw [project, AddMonoidHom.comp_apply]
    by_cases hi : i ∈ J
    · rw [dropRoot_kill hx u e J i hi, map_zero]
      have hz : Basic (0 : Residue F) :=
        ⟨0, ∅, fun _ ↦ .one, ⟨fun _ _ ↦ map_zero _, fun _ _ ↦ map_zero _⟩, by simp⟩
      exact ⟨e, 0, hz, by rw [term_const, map_zero, mul_zero]⟩
    have hn := no_root hx u e J i hi
    have h' : ∀ j ∈ J, j ∈ L := fun j hj ↦ (List.mem_cons.mp (h j hj)).resolve_left
      (fun hji ↦ hi (hji ▸ hj))
    have he (y : Fibre F u) (hy : rootOp u i y = 0) : dropRoot u i y = y := by
      simp [dropRoot, hy]
    rw [he _ hn]
    exact ih h'

theorem project_near {ε : ℝ} (hε : 0 ≤ ε) (L : List ℕ) (x : Fibre F u)
    (h : ∀ i, ‖rootOp u i x‖ ≤ ε) : ‖x - project F u L x‖ ≤ ε := by
  induction L with
  | nil => simpa [project] using hε
  | cons i L ih =>
    have hi : ‖x - dropRoot u i x‖ ≤ ε := by
      change ‖x - (x - coord u u i * rootOp u i x)‖ ≤ ε
      rw [sub_sub_cancel]
      exact (norm_mul_le_of_le (const_le _) (h i)).trans (one_mul _).le
    rw [project, AddMonoidHom.comp_apply,
      ← sub_sub_sub_cancel_right x (project F u L (dropRoot u i x)) (project F u L x)]
    apply norm_diff_le ih
    rw [norm_sub_rev, ← map_sub]
    exact (project_bound _ _).trans hi

theorem density_near [CharP F 2] [PerfectRing F 2] {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    {M : ℝ} (y : Fibre F u) (hM : ‖y‖ ≤ M) (hy : ∀ i, ‖rootOp u i y‖ ≤ η * M) :
    ∃ (n : ℕ) (a : Fin n → Fibre F u), (∀ j, a j ∈ terms F u) ∧
      (∀ j, ‖a j‖ ≤ ‖y‖) ∧ ‖y - ∑ j, a j‖ ≤ η * M := by
  obtain ⟨n, a, ha, hn, he⟩ := annulus_expansion 2 hη hη' y
  have hb (j : Fin n) : ∃ (J : Finset ℕ) (e : Exp) (x : Residue F), Basic x ∧
      term e ((∏ i ∈ J, v i) * x) = a j := by
    obtain ⟨e, z, hz, h⟩ := ha j
    obtain ⟨J, x, hx, rfl⟩ := block_of_grouped hz
    exact ⟨J, e, x, hx, h⟩
  choose J e x hx ha' using hb
  let L := (Finset.univ.biUnion J).toList
  refine ⟨n, fun j ↦ project F u L (a j), ?_, fun j ↦ (project_bound _ _).trans (hn j), ?_⟩
  · intro j
    change project F u L (a j) ∈ terms F u
    rw [← ha' j]
    apply project_mem (hx j)
    intro i hi
    exact Finset.mem_toList.mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hi⟩)
  · have h := (project_bound (y - ∑ j, a j) L).trans he
    rw [map_sub, map_sum] at h
    rw [← sub_sub_sub_cancel_right y _ (project F u L y)]
    apply norm_diff_le (project_near (mul_nonneg hη.le ((norm_nonneg _).trans hM)) L y hy)
    rw [norm_sub_rev]
    exact h.trans (mul_le_mul_of_nonneg_left hM hη.le)

theorem density [CharP F 2] [PerfectRing F 2] {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (y : Fibre F u) (hy : ∀ i, rootOp u i y = 0) :
    ∃ (n : ℕ) (a : Fin n → Fibre F u), (∀ j, a j ∈ terms F u) ∧
      (∀ j, ‖a j‖ ≤ ‖y‖) ∧ ‖y - ∑ j, a j‖ ≤ η * ‖y‖ := by
  apply density_near hη hη' y le_rfl
  intro i
  rw [hy, norm_zero]
  exact mul_nonneg hη.le (norm_nonneg _)

end ScottishThirty.Deformation.Range.PairedLift
end
