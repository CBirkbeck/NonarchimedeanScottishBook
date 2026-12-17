module
public import LocalPerfectoid.Questions.Q20.OpenFixed

/-! # The canonical maps to an open piece and between pieces -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.OpenTensor
open TensorProduct

variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    {S T : Type} [CommRing S] [CommRing T] [Algebra A S] [Algebra A T]
    (φ : S →+* T) (hφ : ∀ a, φ (algebraMap A S a) = algebraMap A T a)

variable (S) in
/-- Restriction of the global algebra to the open piece. -/
def incl : B →+* S ⊗[A] B := Algebra.TensorProduct.includeRight.toRingHom

/-- Restriction to a smaller open piece over an ordinary restriction on scalars. -/
def change : S ⊗[A] B →+* T ⊗[A] B :=
  (Algebra.TensorProduct.map ({ φ with commutes' := hφ } : S →ₐ[A] T) (AlgHom.id A B)).toRingHom

variable (S) in
lemma incl_apply (b : B) : incl A B S b = 1 ⊗ₜ[A] b := rfl

variable (S) in
lemma incl_scalar (a : A) :
    incl A B S (algebraMap A B a) = algebraMap S (S ⊗[A] B) (algebraMap A S a) :=
  (Algebra.TensorProduct.includeRight : B →ₐ[A] S ⊗[A] B).commutes a

lemma change_tmul (s : S) (b : B) :
    change A B φ hφ (s ⊗ₜ[A] b) = φ s ⊗ₜ[A] b := rfl

lemma change_scalar (s : S) :
    change A B φ hφ (algebraMap S (S ⊗[A] B) s) =
      algebraMap T (T ⊗[A] B) (φ s) := rfl

@[simp] lemma change_incl (b : B) :
    change A B φ hφ (incl A B S b) = incl A B T b := by
  rw [incl_apply, change_tmul, map_one, incl_apply]

include hφ in
lemma transfer_unit {a : A} (ha : IsUnit (algebraMap A S a)) :
    IsUnit (algebraMap A T a) := by
  rw [← hφ]
  exact ha.map φ

variable {A B}

lemma agree {U : Type} [CommRing U] [Algebra A U]
    (ψ : U →+* T) (hψ : ∀ a, ψ (algebraMap A U a) = algebraMap A T a) (b : B) :
    change A B φ hφ (incl A B S b) = change A B ψ hψ (incl A B U b) := by
  rw [change_incl, change_incl]

variable {G : Type} [Group G] [MulSemiringAction G B]
    [MulSemiringAction G (S ⊗[A] B)] [MulSemiringAction G (T ⊗[A] B)]
    (hs : ∀ (g : G) (s : S) (b : B), g • (s ⊗ₜ[A] b) = s ⊗ₜ[A] (g • b))
    (ht : ∀ (g : G) (t : T) (b : B), g • (t ⊗ₜ[A] b) = t ⊗ₜ[A] (g • b))

include hs in
lemma incl_smul (g : G) (b : B) :
    incl A B S (g • b) = g • incl A B S b :=
  (hs g 1 b).symm

include hs ht in
/-- Any two actions with the required pure tensor formulas are compatible
with scalar extension. No relationship between their constructions is assumed. -/
lemma change_smul (g : G) (x : S ⊗[A] B) :
    change A B φ hφ (g • x) = g • change A B φ hφ x := by
  induction x with
  | tmul s b => rw [hs, change_tmul, change_tmul, ht]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

end ScottishTwenty.Shell.OpenTensor
end
