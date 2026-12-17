module
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Basis.Basic

/-! # Trace minors on a finite generating set -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Matrix

variable {A B ι : Type} [CommRing A] [CommRing B] [Algebra A B]
    (t : B →ₗ[A] A) (b : ι → B) {r : ℕ}

/-- A square minor of the multiplication pairing of t on the
prescribed generating family. Indices may repeat. -/
def minor (u v : Fin r → ι) : A :=
  (Matrix.of fun i j ↦ t (b (u i) * b (v j))).det

theorem minor_large [Fintype ι] (u v : Fin r → ι) (hr : Fintype.card ι < r) :
    minor t b u v = 0 := by
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt u (by simpa)
  apply det_zero_of_row_eq hij
  ext k
  simp only [of_apply, h]

theorem minor_map {C D : Type} [CommRing C] [CommRing D] [Algebra C D]
    (s : D →ₗ[C] C) (f : A →+* C) (g : B →+* D)
    (he : ∀ x, s (g x) = f (t x)) (u v : Fin r → ι) :
    f (minor t b u v) = minor s (g ∘ b) u v := by
  unfold minor
  rw [RingHom.map_det]
  congr 1
  ext i j
  change f (t (b (u i) * b (v j))) = s (g (b (u i)) * g (b (v j)))
  rw [← map_mul, he]

/-- A unit minor gives independent rows even if the algebra contains
zero divisors. -/
theorem minor_independent (u v : Fin r → ι) (h : IsUnit (minor t b u v)) :
    LinearIndependent A (b ∘ u) := by
  let M := Matrix.of fun i j ↦ t (b (u i) * b (v j))
  let l : B →ₗ[A] (Fin r → A) := LinearMap.pi fun j ↦
    t.comp (LinearMap.mulRight A (b (v j)))
  have hm : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr h
  exact LinearIndependent.of_comp l (show LinearIndependent A (l ∘ b ∘ u)
    from Matrix.linearIndependent_rows_of_isUnit hm)

theorem minor_symm (u v : Fin r → ι) : minor t b v u = minor t b u v := by
  unfold minor
  rw [← Matrix.det_transpose (Matrix.of fun i j ↦ t (b (v i) * b (u j)))]
  congr 1
  ext i j
  simp only [transpose_apply, of_apply, mul_comm]

/-- If the next minors all vanish, Schur complementation expresses
each generator as a combination of the selected columns modulo the
trace radical. -/
theorem minor_interpolate (u v : Fin r → ι) (h : IsUnit (minor t b u v))
    (hl : ∀ u' v' : Fin (r + 1) → ι, minor t b u' v' = 0) (k : ι) :
    ∃ w : Fin r → A, ∀ i, t (b i * (b k - ∑ j, w j • b (v j))) = 0 := by
  let M := Matrix.of fun i j ↦ t (b (u i) * b (v j))
  let _ : Invertible M := Matrix.invertibleOfIsUnitDet M h
  let N : Matrix (Fin r) Unit A := Matrix.of fun i _ ↦ t (b (u i) * b k)
  refine ⟨fun j ↦ (⅟M * N) j (), fun i ↦ ?_⟩
  let C : Matrix Unit (Fin r) A := Matrix.of fun _ j ↦ t (b i * b (v j))
  let D : Matrix Unit Unit A := Matrix.of fun _ _ ↦ t (b i * b k)
  let e : Fin (r + 1) ≃ (Fin r ⊕ Unit) := Fintype.equivOfCardEq (by simp)
  let u' := Sum.elim u (fun _ : Unit ↦ i)
  let v' := Sum.elim v (fun _ : Unit ↦ k)
  have hdet : (Matrix.fromBlocks M N C D).det = 0 := by
    rw [← Matrix.det_submatrix_equiv_self e, ← hl (u' ∘ e) (v' ∘ e)]
    unfold minor
    congr 1
    ext i j
    simp only [submatrix_apply, of_apply, Function.comp_apply]
    cases e i <;> cases e j <;> rfl
  rw [Matrix.det_fromBlocks₁₁, Matrix.mul_assoc, Matrix.det_unique (D - C * (⅟M * N))] at hdet
  have hh := (show IsUnit M.det from h).mul_right_inj.mp
    (hdet.trans (mul_zero M.det).symm)
  change t (b i * b k) - (C * (⅟M * N)) () () = 0 at hh
  rw [Matrix.mul_apply] at hh
  simp only [C, Matrix.of_apply] at hh
  rw [mul_sub, Finset.mul_sum, map_sub, map_sum]
  simp_rw [mul_smul_comm, map_smul, smul_eq_mul]
  simpa only [mul_comm] using hh

/-- The selected rows of a maximal unit minor form a basis when
the trace radical vanishes. -/
theorem minor_basis (hb : Submodule.span A (Set.range b) = ⊤)
    (hn : ∀ x, (∀ y, t (y * x) = 0) → x = 0)
    (u v : Fin r → ι) (h : IsUnit (minor t b u v))
    (hl : ∀ u' v' : Fin (r + 1) → ι, minor t b u' v' = 0) :
    ∃ a : Module.Basis (Fin r) A B, ∀ i, a i = b (u i) := by
  have hsp : ⊤ ≤ Submodule.span A (Set.range (b ∘ u)) := by
    rw [← hb]
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    obtain ⟨w, hw⟩ := minor_interpolate t b v u (by rw [minor_symm]; exact h) hl k
    let x := b k - ∑ j, w j • b (u j)
    have he : x = 0 := by
      apply hn
      let g := t.comp (LinearMap.mulRight A x)
      have hg : g = 0 := by
        apply LinearMap.ext_on hb
        rintro _ ⟨i, rfl⟩
        exact hw i
      exact fun y ↦ DFunLike.congr_fun hg y
    rw [sub_eq_zero.mp he]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact ⟨Module.Basis.mk (minor_independent t b u v h) hsp,
    fun i ↦ Module.Basis.mk_apply _ _ i⟩

end ScottishTwenty.Shell
end
