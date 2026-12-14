module

public import LocalPerfectoid.Questions.Q05.FiveBasic
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain

@[expose] public section

namespace ScottishFive
variable {B : Type*} [CommRing B]

/-- The finite head of a branch ring. This retains the first `N` exceptional
coordinates and requires every subsequent coordinate to equal the main one. -/
def trunc (g : ℕ → B) (N : ℕ) : Subring (B × (ℕ → B)) where
  carrier := {x | x ∈ branches (RingHom.id B) g ∧ ∀ i ≥ N, x.2 i = x.1}
  one_mem' := ⟨one_mem _, fun _ _ => rfl⟩
  zero_mem' := ⟨zero_mem _, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, h'⟩
    exact ⟨add_mem hx hy, fun i hi => congrArg₂ (· + ·) (h i hi) (h' i hi)⟩
  neg_mem' := by
    rintro x ⟨hx, h⟩
    exact ⟨neg_mem hx, fun i hi => congrArg Neg.neg (h i hi)⟩
  mul_mem' := by
    rintro x y ⟨hx, h⟩ ⟨hy, h'⟩
    exact ⟨mul_mem hx hy, fun i hi => congrArg₂ (· * ·) (h i hi) (h' i hi)⟩

theorem trunc_le (g : ℕ → B) (N : ℕ) : trunc g N ≤ branches (RingHom.id B) g :=
  fun _ hx => hx.1

/-- Identify the two `ℤ`-algebra structures on the polynomial ring for
finite type inference in generic lemmas. -/
instance intPolynomial_finiteType :
    @Algebra.FiniteType ℤ (Polynomial ℤ) _ _ (Ring.toIntAlgebra _) := by
  rw [Subsingleton.elim (Ring.toIntAlgebra _) (inferInstance : Algebra ℤ (Polynomial ℤ))]
  infer_instance

private def truncDiag (g : ℕ → B) (N : ℕ) : B →+* trunc g N where
  toFun b := ⟨(b, fun _ => b), ⟨fun i => by change g i ∣ b - b; simp,
      by change {i : ℕ | b ≠ b}.Finite; simp⟩, fun _ _ => rfl⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' := fun _ _ => rfl
  map_add' := fun _ _ => rfl

/-- A finite head is a submodule of a finite product over the coefficient
ring under the diagonal action. -/
instance trunc_finiteType (g : ℕ → B) (N : ℕ) [Algebra.FiniteType ℤ B] :
    Algebra.FiniteType ℤ (trunc g N) := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℤ B
  let : Algebra B (trunc g N) := (truncDiag g N).toAlgebra
  let f : trunc g N →ₗ[B] B × (Fin N → B) :=
    { toFun := fun x => (x.val.1, fun i => x.val.2 i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have h0 : x.val.1 = y.val.1 := congrArg (fun z : B × (Fin N → B) => z.1) h
    refine Prod.ext h0 (funext fun i => ?_)
    by_cases hi : i < N
    · exact congrFun (congrArg Prod.snd h) ⟨i, hi⟩
    · rw [x.property.2 i (le_of_not_gt hi), y.property.2 i (le_of_not_gt hi), h0]
  have : Module.Finite B (trunc g N) := Module.Finite.of_injective f hf
  exact Algebra.FiniteType.trans (S := B) inferInstance inferInstance

instance trunc_reduced (g : ℕ → B) (N : ℕ) [IsReduced B] : IsReduced (trunc g N) :=
  isReduced_of_injective (trunc g N).subtype Subtype.val_injective

def center (g : ℕ → B) (N : ℕ) : trunc g N →+* B :=
  (RingHom.fst _ _).comp (trunc g N).subtype

def inclusion (g : ℕ → B) (N : ℕ) : trunc g N →+* branches (RingHom.id B) g :=
  Subring.inclusion (trunc_le g N)

def truncation (g : ℕ → B) (N : ℕ) : branches (RingHom.id B) g →+* trunc g N where
  toFun x := ⟨(x.val.1, fun i => if i < N then x.val.2 i else x.val.1), by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ite_eq_right (not_lt.mpr hi)⟩
    · change g i ∣ (if i < N then x.val.2 i else x.val.1) - x.val.1
      split
      · exact x.property.1 i
      · simp
    · refine (Set.finite_Iio N).subset ?_
      intro i hi
      by_contra h
      exact hi (ite_eq_right (show ¬i < N from h))⟩
  map_one' := by
    apply Subtype.ext
    refine Prod.ext rfl (funext fun i => ?_)
    change (if i < N then (1 : B) else 1) = 1
    simp
  map_zero' := by
    apply Subtype.ext
    refine Prod.ext rfl (funext fun i => ?_)
    change (if i < N then (0 : B) else 0) = 0
    simp
  map_add' x y := by
    apply Subtype.ext
    refine Prod.ext rfl (funext fun i => ?_)
    change (if i < N then x.val.2 i + y.val.2 i else x.val.1 + y.val.1) =
      (if i < N then x.val.2 i else x.val.1) + (if i < N then y.val.2 i else y.val.1)
    split <;> rfl
  map_mul' x y := by
    apply Subtype.ext
    refine Prod.ext rfl (funext fun i => ?_)
    change (if i < N then x.val.2 i * y.val.2 i else x.val.1 * y.val.1) =
      (if i < N then x.val.2 i else x.val.1) * (if i < N then y.val.2 i else y.val.1)
    split <;> rfl

theorem inclusion_truncation_of_mem (g : ℕ → B) (N : ℕ) (x : branches (RingHom.id B) g)
    (hx : x.val ∈ trunc g N) : inclusion g N (truncation g N x) = x := by
  apply Subtype.ext
  refine Prod.ext rfl (funext fun i => ?_)
  change (if i < N then x.val.2 i else x.val.1) = x.val.2 i
  split
  · rfl
  · rename_i hi
    exact (hx.2 i (le_of_not_gt hi)).symm

theorem truncation_inclusion (g : ℕ → B) (N : ℕ) (x : trunc g N) :
    truncation g N (inclusion g N x) = x := by
  apply Subtype.ext
  exact congrArg (fun z : branches (RingHom.id B) g => z.val) (inclusion_truncation_of_mem g N (inclusion g N x) x.property)

def spike (g : ℕ → B) (n : ℕ) : branches (RingHom.id B) g :=
  ⟨(0, fun i => if n = i then g i else 0), by
    refine ⟨fun i => ?_, (Set.finite_singleton n).subset ?_⟩
    · change g i ∣ (if n = i then g i else 0) - 0
      split <;> simp
    · intro i hi
      by_contra h
      exact hi (ite_eq_right (Ne.symm (show i ≠ n from h)))⟩

theorem truncation_spike (g : ℕ → B) {n N : ℕ} (h : N ≤ n) :
    truncation g N (spike g n) = 0 := by
  apply Subtype.ext
  refine Prod.ext rfl (funext fun i => ?_)
  change (if i < N then if n = i then g i else 0 else 0) = 0
  split
  · rename_i hi
    exact ite_eq_right (ne_of_gt (lt_of_lt_of_le hi h))
  · rfl

end ScottishFive
