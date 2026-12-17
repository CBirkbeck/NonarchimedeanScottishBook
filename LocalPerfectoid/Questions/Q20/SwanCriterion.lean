module

public import LocalPerfectoid.Questions.Q20.RootDescent
public import LocalPerfectoid.Questions.Q20.SwanGeneric
public import LocalPerfectoid.Questions.Q20.SwanGlueIntegral
public import LocalPerfectoid.Questions.Q20.EtaleBridge
public import LocalPerfectoid.Questions.Q20.EtaleModel
public import LocalPerfectoid.Questions.Q20.PrincipalDescent
public import LocalPerfectoid.Questions.Q20.TateDescent

/-! # Swan seminormality detects finite étaleness over perfectoid rings -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti TauCeti.Huber TauCeti.Perfectoid TensorProduct

section Integral

variable (p : ℕ) [hp : Fact p.Prime] {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] [IsIntegralPerfectoid p A]

include p in
/-- All integral perfectoid rings satisfy the square and cube test,
including rings with p-torsion. -/
theorem integral_perfectoid_swan : SwanSeminormal A :=
  swan_glue (p := p) (fun S _ _ h ↦ swan_generic (p := p) S h)

include p in
theorem integral_etale_iff_projective_swan [Module.Finite A B] :
    Algebra.Etale A B ↔ Module.Projective A B ∧ SwanSeminormal B := by
  constructor
  · intro h
    have : Module.FinitePresentation A B :=
      Module.FinitePresentation.of_finite_of_finitePresentation A B
    exact ⟨Module.Flat.projective_of_finitePresentation,
      etale_swan (A := A) (integral_perfectoid_swan p)⟩
  rintro ⟨_, hs⟩
  exact swan_etale p hs

end Integral

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

local notation "S" => powerBoundedSubring A

include p in
/-- A finite algebra over a complete Hausdorff perfectoid Tate ring is
étale exactly when it is projective and Swan-seminormal. -/
theorem etale_iff_projective_swan [Module.Finite A B] :
    Algebra.Etale A B ↔ Module.Projective A B ∧ SwanSeminormal B := by
  constructor
  · intro h
    have : Module.FinitePresentation A B :=
      Module.FinitePresentation.of_finite_of_finitePresentation A B
    exact ⟨Module.Flat.projective_of_finitePresentation,
      etale_swan (Laurent.perfectoid_swan (A := A) (p := p))⟩
  rintro ⟨_, hs⟩
  exact swan_etale_tate p hs

variable {p}

/-- It suffices to exhibit any finite projective Swan model over the base
lattice, without identifying its image with the integral closure. -/
theorem perfectoid_of_swan_model [Algebra.IsIntegral A B] {C : Type}
    [CommRing C] [Algebra (S) C] [Module.Finite (S) C] [Module.Projective (S) C]
    (hs : SwanSeminormal C) (e : (C ⊗[↥(S)] A) ≃ₐ[↥(S)] B)
    (w : S) (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion B w p hw := by
  have : Algebra.Etale (S) C := swan_etale p hs
  exact perfectoid_of_etale_model e w hw

/-- With finite projectivity and Swan seminormality on the generic fibre,
the question for uniform completion agrees with the question in the
ordinary module topology. -/
theorem projective_swan_iff [Module.Finite A B] [Module.Projective A B]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
    [CompleteSpace B] [T2Space B] [IsModuleTopology A B]
    (hs : SwanSeminormal B) (w : S) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw ↔ IsPerfectoidTateRing p B := by
  have : Algebra.Etale A B := swan_etale_tate p hs
  exact etale_iff w hw

end ScottishTwenty.Content
end
