module
public import LocalPerfectoid.Questions.Q25.AffineOpen
public import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Existence
public import TauCeti.RingTheory.Perfectoid.Field

/-! # Parameters on analytic charts over a perfectoid base -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace

set_option maxHeartbeats 1800000

/-- The divisibility needed to test Frobenius at the initial stage of
any tower of affinoid inverse images. -/
def HasParameters (X : PreAdicSpace.{0}) (p : ℕ) : Prop :=
  ∀ a : AffineOpen X, ∃ v : a.B, IsPseudoUniformizer v ∧
    ∃ d ∈ a.S.plus, (p : a.B) = v^p * d

namespace HasParameters

variable (p : ℕ) [hp : Fact p.Prime]
    {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]

/-- A strictly stronger divisibility in a perfectoid ring. The multiplier
is topologically nilpotent, so belongs to every choice of plus ring. -/
theorem strict [IsPerfectoidTateRing p B] :
    ∃ v d : B, IsPseudoUniformizer v ∧ IsTopologicallyNilpotent d ∧
      (p : B) = v^p * d := by
  obtain ⟨π⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := B)
  obtain ⟨c,hc⟩ := π.rootPB_pow_dvd 0
  have he : (p : B) = π.root 0 ^ p * c.val := by
    have h := congrArg (powerBoundedSubring B).subtype hc
    rw [map_natCast,map_mul,map_pow] at h
    rw [←π.coe_rootPB 0]
    exact h
  refine ⟨π.root 1, c.val * π.root 0 ^ (p-1), π.isPseudoUniformizer_root 1,
    (mem_powerBoundedSubring.mp c.property).isTopologicallyNilpotent_mul
      ((π.isPseudoUniformizer_root 0).isTopologicallyNilpotent.pow
        (Nat.sub_pos_of_lt hp.out.one_lt).ne'),?_⟩
  rw [he,π.root_succ_pow 0,mul_comm c.val,←mul_assoc,←pow_succ',Nat.sub_add_cancel hp.out.one_le]

variable {X : PreAdicSpace.{0}}

theorem of_perfectoid [IsPerfectoidTateRing p B] (S : Pair B) (Q : PairOfDefinition B)
    (hQ : Q.ringOfDefinition ≤ S.plus) (f : X ⟶ aff S Q hQ) : HasParameters X p := by
  obtain ⟨v,d,hv,hd,he⟩ := strict (B := B) p
  intro a
  let g := presentationLimitHomPairHom Q a.Q S a.S hQ a.hQ (a.j ≫ f)
  refine ⟨g.toRingHom v,hv.map g.continuous_toRingHom,g.toRingHom d,
    g.map_mem_plus d (S.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent hd),?_⟩
  simpa only [map_natCast,map_mul,map_pow] using congrArg g.toRingHom he

theorem of_field {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsPerfectoidField p K] (S : Pair K) (Q : PairOfDefinition K)
    (hQ : Q.ringOfDefinition ≤ S.plus) (f : X ⟶ aff S Q hQ) : HasParameters X p := by
  have : IsPerfectoidTateRing p K := isPerfectoidField_iff_isPerfectoidTateRing.mp inferInstance
  exact of_perfectoid p S Q hQ f

end HasParameters

end ScottishTwentyFive.Eventual.Rigid
end
