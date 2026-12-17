module
public import LocalPerfectoid.Questions.Q20.OpenOrder
public import LocalPerfectoid.Questions.Q20.OpenChange

/-! # Compatible actions on the open pieces and their overlaps -/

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

include hp hi hd G

/-- The normalized trace guarantees injectivity on an overlap once the
parameter is a unit on either adjacent piece. -/
theorem overlap_faithful {S T : Type} [CommRing S] [CommRing T]
    [Algebra A S] [Algebra A T] (φ : S →+* T)
    (hφ : ∀ a, φ (algebraMap A S a) = algebraMap A T a)
    (hu : IsUnit (algebraMap A S d)) :
    Injective (algebraMap T (T ⊗[A] B)) :=
  open_faithful p T G hi hd (transfer_unit A φ hφ hu)

variable {ι : Type} (E : ι → Type) [∀ i, CommRing (E i)] [∀ i, Algebra A (E i)]
    (hu : ∀ i, IsUnit (algebraMap A (E i) d))

include hu in
/-- Simultaneous choice of the group actions on an arbitrary family of
pieces. Use `OpenTensor.change_smul` between any two such pieces. -/
theorem open_family :
    ∃ (_ : ∀ i, MulSemiringAction G (E i ⊗[A] B))
      (_ : ∀ i, SMulCommClass G (E i) (E i ⊗[A] B))
      (_ : ∀ i, Algebra.IsInvariant (E i) (E i ⊗[A] B) G),
      (∀ i, Injective (algebraMap (E i) (E i ⊗[A] B))) ∧
      ∀ i (g : G) (s : E i) (b : B), g • (s ⊗ₜ[A] b) = s ⊗ₜ[A] (g • b) := by
  choose act hc hv he using fun i ↦ open_action p (E i) G hi hd (hu i)
  exact ⟨act, hc, hv, fun i ↦ (he i).1, fun i ↦ (he i).2⟩

end ScottishTwenty.Shell
end
