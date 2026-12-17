module
public import LocalPerfectoid.Questions.Q20.OpenPieces

/-! # All algebraic maps for adjacent open cuts -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TensorProduct Function TauCeti.Huber TauCeti.Perfectoid OpenTensor

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    {B : Type} [CommRing B] [Algebra A B]
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G B]
    [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    (hi : Injective (algebraMap A B)) {d : A} (hd : (p : A) ∣ d)
    {E F : ℕ → Type} [∀ i, CommRing (E i)] [∀ i, CommRing (F i)]
    [∀ i, Algebra A (E i)] [∀ i, Algebra A (F i)]
    (L : ∀ i, E i →+* F i) (R : ∀ i, E (i + 1) →+* F i)
    (hL : ∀ i a, L i (algebraMap A (E i) a) = algebraMap A (F i) a)
    (hR : ∀ i a, R i (algebraMap A (E (i + 1)) a) = algebraMap A (F i) a)
    (hu : ∀ i, IsUnit (algebraMap A (E i) d))

include hp hi hd hu

local notation "H" => (fun i ↦ E i ⊗[A] B)
local notation "J" => (fun i ↦ F i ⊗[A] B)

theorem open_cuts :
    let l := fun i ↦ change A B (L i) (hL i)
    let r := fun i ↦ change A B (R i) (hR i)
    let f := fun i ↦ incl A B (E i)
    let s := fun i ↦ algebraMap (F i) (J i)
    ∃ (_ : ∀ i, MulSemiringAction G (H i))
      (_ : ∀ i, SMulCommClass G (E i) (H i))
      (_ : ∀ i, Algebra.IsInvariant (E i) (H i) G)
      (_ : ∀ i, MulSemiringAction G (J i))
      (_ : ∀ i, SMulCommClass G (F i) (J i))
      (_ : ∀ i, Algebra.IsInvariant (F i) (J i) G),
      (∀ i, Injective (algebraMap (E i) (H i))) ∧
      (∀ i, Injective (s i)) ∧
      (∀ i x, l i (algebraMap (E i) (H i) x) = s i (L i x)) ∧
      (∀ i x, r i (algebraMap (E (i + 1)) (H (i + 1)) x) = s i (R i x)) ∧
      (∀ (g : G) i x, l i (g • x) = g • l i x) ∧
      (∀ (g : G) i x, r i (g • x) = g • r i x) ∧
      (∀ i x, f i (algebraMap A B x) = algebraMap (E i) (H i) (algebraMap A (E i) x)) ∧
      (∀ i (g : G) x, f i (g • x) = g • f i x) ∧
      (∀ i x, l i (f i x) = r i (f (i + 1) x)) := by
  obtain ⟨ha, hc, hv, he, hh⟩ := open_family p G hi hd E hu
  obtain ⟨ja, jc, jv, je, jh⟩ := open_family p G hi hd F
    (fun i ↦ transfer_unit A (L i) (hL i) (hu i))
  exact ⟨ha, hc, hv, ja, jc, jv, he, je,
    fun i ↦ change_scalar A B (L i) (hL i),
    fun i ↦ change_scalar A B (R i) (hR i),
    fun g i ↦ change_smul (L i) (hL i) (hh i) (jh i) g,
    fun g i ↦ change_smul (R i) (hR i) (hh (i + 1)) (jh i) g,
    fun i ↦ incl_scalar A B (E i), fun i ↦ incl_smul (hh i),
    fun i ↦ agree (L i) (hL i) (R i) (hR i)⟩

end ScottishTwenty.Shell
end
