module
public import LocalPerfectoid.Questions.Q20.AndreCover
public import LocalPerfectoid.Questions.Q20.EtalePurity
public import LocalPerfectoid.Questions.Q20.EtaleReduction

/-! # Uniform completion of arbitrary integral Swan-seminormal algebras -/

@[expose] public section
noncomputable section
open TauCeti TauCeti.Huber TauCeti.Perfectoid ScottishTwenty

variable (p : ℕ) [Fact p.Prime]

/-- Perfectoidness ascends along finite étale extensions in the module topology. -/
theorem ScottishTwenty.perfectoid_finite_etale
    (A B : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Module.Finite A B] [Algebra.Etale A B]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
    [CompleteSpace B] [T2Space B] [IsModuleTopology A B] :
    IsPerfectoidTateRing p B :=
  Purity.etale_ascent_of_cover (Purity.andre_cover p) A B

theorem ScottishTwenty.etale_ascent : Shell.EtaleAscent p := by
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact perfectoid_finite_etale p A B

variable (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A] (B : Type) [CommRing B] [Algebra A B]

/-- Problem 20 for the actual Swan seminormalization of a finite algebra. -/
theorem ScottishTwenty.swan_finite [Module.Finite A B]
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    SwanObject.Statement p w hw B :=
  (Shell.finite_iff_etale p).mpr (etale_ascent p) A w hw B

/-- The uniform completion assertion in all characteristics. No finiteness
or subintegrality condition is imposed on the integral extension. -/
theorem LocalPerfectoid.ScottishBook.problem20 [Algebra.IsIntegral A B]
    (hs : SwanSeminormal B) (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw :=
  Shell.perfectoid_of_etale_ascent p (etale_ascent p) w hw hs

end
