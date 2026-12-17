module
public import LocalPerfectoid.Questions.Q20.FiniteUniform

/-! # The finite étale topology on the actual open tensor products -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TensorProduct Function Topology TauCeti.Huber TauCeti.Perfectoid

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
    {d : A} (he : ∀ (R : Type) [CommRing R] [Algebra A R],
      IsUnit (algebraMap A R d) → Algebra.Etale R (R ⊗[A] B))
    {ι : Type} (S : ι → Type) [∀ i, CommRing (S i)] [∀ i, Algebra A (S i)]
    [∀ i, UniformSpace (S i)] [∀ i, IsUniformAddGroup (S i)] [∀ i, IsTopologicalRing (S i)]
    [∀ i, IsTateRing (S i)] [∀ i, CompleteSpace (S i)] [∀ i, T2Space (S i)] [∀ i, IsUniform (S i)]
    (hu : ∀ i, IsUnit (algebraMap A (S i) d))

local notation "T" => (fun i ↦ S i ⊗[A] B)

include he hu in
theorem open_uniform_family :
    letI : ∀ i, UniformSpace (T i) := fun i ↦ finiteUniform (S i) (T i)
    ∃ (_ : ∀ i, IsUniformAddGroup (T i)) (_ : ∀ i, IsTopologicalRing (T i))
      (_ : ∀ i, IsModuleTopology (S i) (T i)) (_ : ∀ i, IsTateRing (T i)),
      (∀ i, T2Space (T i)) ∧ (∀ i, CompleteSpace (T i)) ∧ ∀ i, IsUniform (T i) := by
  have : ∀ i, Algebra.Etale (S i) (T i) := fun i ↦ he (S i) (hu i)
  exact finite_family S T

variable (p : ℕ) [hp : Fact p.Prime] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A] (G : Type) [Group G] [Fintype G]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    (hi : Injective (algebraMap A B)) (hd : (p : A) ∣ d)

include hp hi hd he hu in
/-- The open family with its topology, fixed subrings and continuous actions.
No uniformity or topology is assumed on the global finite algebra. -/
theorem open_topological_family :
    letI : ∀ i, UniformSpace (T i) := fun i ↦ finiteUniform (S i) (T i)
    ∃ (_ : ∀ i, IsUniformAddGroup (T i)) (_ : ∀ i, IsTopologicalRing (T i))
      (_ : ∀ i, IsModuleTopology (S i) (T i)) (_ : ∀ i, IsTateRing (T i))
      (_ : ∀ i, T2Space (T i)) (_ : ∀ i, CompleteSpace (T i)) (_ : ∀ i, IsUniform (T i))
      (_ : ∀ i, MulSemiringAction G (T i)) (_ : ∀ i, SMulCommClass G (S i) (T i))
      (_ : ∀ i, Algebra.IsInvariant (S i) (T i) G),
      (∀ i, IsEmbedding (algebraMap (S i) (T i))) ∧
      (∀ i (g : G), Continuous (MulSemiringAction.toRingHom G (T i) g)) ∧
      ∀ i (g : G) (s : S i) (b : B), g • (s ⊗ₜ[A] b) = s ⊗ₜ[A] (g • b) := by
  let : ∀ i, UniformSpace (T i) := fun i ↦ finiteUniform (S i) (T i)
  obtain ⟨hg, hr, hm, ht, h₂, hc, hw⟩ := open_uniform_family he S hu
  obtain ⟨ha, hk, hv, hj, heq⟩ := open_family p G hi hd S hu
  refine ⟨hg, hr, hm, ht, h₂, hc, hw, ha, hk, hv, ?_, ?_, heq⟩
  · exact fun i ↦ open_embedding G (hj i) (open_nat_unit p (S i) hd (hu i) Fintype.card_pos)
  · exact fun i ↦ continuous_smul (S := S i) G

end ScottishTwenty.Shell
end
