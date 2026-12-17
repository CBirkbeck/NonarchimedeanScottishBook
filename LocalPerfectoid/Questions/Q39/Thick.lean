module
public import LocalPerfectoid.Questions.Q39.Refinement
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Alternating cochains on affine charts modulo πᵐ

We reduce the integral chart arrays before taking kernels. Thus a cocycle
modulo πᵐ need not be represented by a closed integral array. The
unaugmented convention gives the actual degree-zero sections.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Thick

variable {R α β : Type*} [CommRing R] (f : α → R) (h : β → R) (π : R) (m : ℕ)

def multiples (n : ℕ) : Submodule R (regularAlt f (n + 1)) :=
  LinearMap.range (π ^ m • (LinearMap.id : regularAlt f (n + 1) →ₗ[R] regularAlt f (n + 1)))

/-- Degree n cochains in the thickened alternating complex. -/
abbrev C (n : ℕ) := regularAlt f (n + 1) ⧸ multiples f π m n

abbrev mk (n : ℕ) := (multiples f π m n).mkQ

theorem mk_eq_zero {n : ℕ} (x : regularAlt f (n + 1)) :
    mk f π m n x = 0 ↔ ∃ y : regularAlt f (n + 1), π ^ m • y = x := by
  rw [mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rfl

def induced {n l : ℕ} (u : regularAlt f (n + 1) →ₗ[R] regularAlt h (l + 1)) :
    C f π m n →ₗ[R] C h π m l :=
  (multiples f π m n).mapQ (multiples h π m l) u (by
    rintro _ ⟨x, rfl⟩
    exact ⟨u x, (map_smul u (π ^ m) x).symm⟩)

def reduced {k : ℕ} (t : Fin k → α) :=
  chart f t ⧸ Ideal.span {algebraMap R (chart f t) π ^ m}

instance {k : ℕ} (t : Fin k → α) : CommRing (reduced f π m t) :=
  Ideal.Quotient.commRing (Ideal.span {algebraMap R (chart f t) π ^ m})

instance {k : ℕ} (t : Fin k → α) : Algebra R (reduced f π m t) :=
  Ideal.Quotient.algebra R (I := Ideal.span {algebraMap R (chart f t) π ^ m})

instance {k : ℕ} (t : Fin k → α) : Module R (reduced f π m t) :=
  Algebra.toModule

def reduce {k : ℕ} (t : Fin k → α) : chart f t →ₐ[R] reduced f π m t :=
  Ideal.Quotient.mkₐ R (Ideal.span {algebraMap R (chart f t) π ^ m})

theorem reduce_surj {k : ℕ} (t : Fin k → α) : Function.Surjective (reduce f π m t) :=
  Ideal.Quotient.mkₐ_surjective R (Ideal.span {algebraMap R (chart f t) π ^ m})

def entry {n : ℕ} (t : Fin (n + 1) → α) : regularAlt f (n + 1) →ₗ[R] chart f t where
  toFun x := ⟨x.val t, x.property.1 t⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem reduce_zero {k : ℕ} (t : Fin k → α) (x : chart f t) :
    reduce f π m t x = 0 ↔ ∃ y : chart f t, π ^ m • y = x := by
  change Ideal.Quotient.mk (Ideal.span {algebraMap R (chart f t) π ^ m}) x = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  simp only [Algebra.smul_def, map_pow, eq_comm]
  rfl

def value {n : ℕ} (t : Fin (n + 1) → α) : C f π m n →+ reduced f π m t :=
  QuotientAddGroup.lift (multiples f π m n).toAddSubgroup
    ((reduce f π m t).toAddMonoidHom.comp (entry f t).toAddMonoidHom) (by
    rintro _ ⟨x, rfl⟩
    apply (reduce_zero f π m t _).mpr
    exact ⟨entry f t x, rfl⟩)

theorem value_mk {n : ℕ} (t : Fin (n + 1) → α) (x : regularAlt f (n + 1)) :
    value f π m t (mk f π m n x) = reduce f π m t (entry f t x) := rfl

theorem value_smul {n : ℕ} (t : Fin (n + 1) → α) (r : R) (x : C f π m n) :
    value f π m t (r • x) = r • value f π m t x := by
  obtain ⟨x, rfl⟩ := (multiples f π m n).mkQ_surjective x
  change value f π m t (r • mk f π m n x) = _
  rw [← map_smul, value_mk, map_smul, map_smul]
  rfl

variable [Finite α]

def integralD (n : ℕ) : regularAlt f (n + 1) →ₗ[R] regularAlt f (n + 2) :=
  ((d f _).comp (regularAlt f _).subtype).codRestrict _ (fun x ↦ (d_mem f x.property).1)

def D (n : ℕ) : C f π m n →ₗ[R] C f π m (n + 1) :=
  induced f f π m (integralD f n)

theorem D_mk {n : ℕ} (x : regularAlt f (n + 1)) :
    D f π m n (mk f π m n x) = mk f π m (n + 1) (integralD f n x) := rfl

theorem DD {n : ℕ} (x : C f π m n) : D f π m (n + 1) (D f π m n x) = 0 := by
  obtain ⟨x, rfl⟩ := (multiples f π m n).mkQ_surjective x
  rw [D_mk, D_mk, show integralD f _ (integralD f _ x) = 0 from
    Subtype.ext (delta_squared f x.property.1), map_zero]

abbrev Z (n : ℕ) := LinearMap.ker (D f π m n)

def boundary (n : ℕ) : C f π m n →ₗ[R] Z f π m (n + 1) :=
  (D f π m n).codRestrict _ (fun x ↦ DD f π m x)

def boundaries : ∀ n : ℕ, Submodule R (Z f π m n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (boundary f π m n)

abbrev H (n : ℕ) := Z f π m n ⧸ boundaries f π m n
abbrev cls (n : ℕ) := (boundaries f π m n).mkQ

theorem cls_zero_iff (x : Z f π m 0) : cls f π m 0 x = 0 ↔ x = 0 := by
  rw [cls, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, boundaries, Submodule.mem_bot]

theorem cls_succ_iff {n : ℕ} (x : Z f π m (n + 1)) :
    cls f π m (n + 1) x = 0 ↔ ∃ y, D f π m n y = x.val := by
  rw [cls, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, boundaries]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, Subtype.ext hy⟩⟩

variable [Finite β]

def integralPull (n : ℕ) : regularAlt f (n + 1) →ₗ[R] regularAlt (combine f h) (n + 1) :=
  ((restriction f h _).comp (regularAlt f _).subtype).codRestrict _ (by
    intro x
    change restriction f h _ x.val ∈ regularAlt (combine f h) _
    obtain ⟨b, y, hy, e⟩ := (alternating_iff f _).mp x.property
    rw [← e, restriction_fraction f h (le_refl b)]
    have hy' := productPull_mem f h (le_refl b) hy
    exact ⟨regular_fraction _ hy'.2, alternating_fraction _ _ hy'.1⟩)

theorem integralPull_D (n : ℕ) (x : regularAlt f (n + 1)) :
    integralD (combine f h) n (integralPull f h n x) =
      integralPull f h (n + 1) (integralD f n x) := by
  apply Subtype.ext
  change delta (combine f h) (restriction f h _ x.val) = restriction f h _ (delta f x.val)
  obtain ⟨b, y, _, e⟩ := (alternating_iff f _).mp x.property
  rw [← e, restriction_fraction f h (le_refl b), delta_fraction, delta_fraction,
    restriction_fraction f h (le_refl b)]
  exact congrArg (fraction (combine f h) b) (differential_productPull f h (le_refl b) y)

def pull (n : ℕ) : C f π m n →ₗ[R] C (combine f h) π m n :=
  induced f _ π m (integralPull f h n)

omit [Finite β] in
theorem pull_mk {n : ℕ} (x : regularAlt f (n + 1)) :
    pull f h π m n (mk f π m n x) = mk (combine f h) π m n (integralPull f h n x) := rfl

theorem pull_D {n : ℕ} (x : C f π m n) :
    D (combine f h) π m n (pull f h π m n x) = pull f h π m (n + 1) (D f π m n x) := by
  obtain ⟨x, rfl⟩ := (multiples f π m n).mkQ_surjective x
  rw [pull_mk, D_mk, D_mk, pull_mk, integralPull_D]

def pullCycles (n : ℕ) : Z f π m n →ₗ[R] Z (combine f h) π m n :=
  ((pull f h π m n).comp (Z f π m n).subtype).codRestrict _ (by
    intro x
    exact (pull_D f h π m x.val).trans
      ((congrArg (pull f h π m (n + 1)) (show D f π m n x.val = 0 from x.property)).trans
        (map_zero _)))

def pullClasses (n : ℕ) : H f π m n →ₗ[R] H (combine f h) π m n :=
  (boundaries f π m n).mapQ (boundaries (combine f h) π m n) (pullCycles f h π m n) (by
    cases n with
    | zero => rw [boundaries]; exact bot_le
    | succ n =>
      rw [boundaries, boundaries]
      rintro _ ⟨x, rfl⟩
      exact ⟨pull f h π m n x, Subtype.ext (pull_D f h π m x)⟩)

theorem pullClasses_cls {n : ℕ} (x : Z f π m n) :
    pullClasses f h π m n (cls f π m n x) =
      cls (combine f h) π m n (pullCycles f h π m n x) := rfl

end ScottishThirtyNine.Charts.Thick
end
