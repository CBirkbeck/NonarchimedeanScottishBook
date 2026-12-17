module

public import LocalPerfectoid.Questions.Q20.PrincipalDescent
public import LocalPerfectoid.Questions.Q20.ProjectiveRoots

/-! # Uniform completion for a finite projective integral lattice -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti TauCeti.Huber TauCeti.Perfectoid Kummer

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

local notation "S" => powerBoundedSubring A
local notation "T" => plus A B

variable [Module.Finite (powerBoundedSubring A) (plus A B)]
    [Module.Projective (powerBoundedSubring A) (plus A B)]

include p in
omit [Algebra.IsIntegral A B] in
/-- The integral closure is finite étale if finite projective. -/
theorem lattice_etale (hs : SwanSeminormal B) : Algebra.Etale (S) (T) :=
  swan_etale p (Tame.swan_plus hs)

/-- No derivative, choice of basis or restriction on p-torsion is needed. -/
theorem perfectoid_projective (hs : SwanSeminormal B)
    (w : S) (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion B w p hw := by
  have := lattice_etale (A := A) (p := p) hs
  obtain ⟨v, hv, hd, _⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (R := A) (p := p)
  apply completion_of_surjective B w hw v hv hd
  intro x
  obtain ⟨y, hy⟩ := lattice_roots («S» := ↥(S)) (p := p) x
  refine ⟨y, dvd_trans ?_ hy⟩
  simpa only [parameter, map_pow, map_natCast] using map_dvd (algebraMap (S) (T)) hd

end ScottishTwenty.Content
end
