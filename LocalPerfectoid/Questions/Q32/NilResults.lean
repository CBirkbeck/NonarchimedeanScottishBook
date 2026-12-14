module
public import LocalPerfectoid.Questions.Q32.NilSheafy
public import LocalPerfectoid.Questions.Q32.NilCoordinates
public import LocalPerfectoid.Questions.Q32.NilArtin
public import LocalPerfectoid.Questions.Q32.NilTensor
public import LocalPerfectoid.Questions.Q32.NilTensorPi
public import LocalPerfectoid.Questions.Q32.AnalyticTranslationDomains
public import TauCeti.RingTheory.Huber.TensorProduct.Unit

/-! # Problem 32 for nilpotent thickenings and zero-dimensional affinoids -/
public section
namespace LocalPerfectoid.ScottishBook
open TauCeti.Huber TauCeti.Perfectoid

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [CompleteSpace A] [T2Space A] [IsTateRing A]
    [Algebra K A] [IsAdicHom (algebraMap K A)]
    (B : Type) [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    [IsTateRing B] [Algebra K B] [IsAdicHom (algebraMap K B)]

omit [IsUniformAddGroup A] [CompleteSpace K] [CompleteSpace A] [T2Space A] in
theorem SplitNil.base_change_sheafy {C ι : Type} [CommRing C] [TopologicalSpace C]
    [IsTopologicalRing C] [IsTateRing C] [Algebra K C] [IsAdicHom (algebraMap K C)]
    [Fintype ι] (d : SplitNil C B ι)
    (hc : ∀ x, d.inc (algebraMap K C x) = algebraMap K B x)
    (hs : IsStablyUniform (CompletedTensor K A C)) :
    IsSheafyRing (CompletedTensor K A B) := by
  exact (d.tensor K A hc).sheafy

variable [T2Space B] [ContinuousSMul K B] [Module.Finite K B]

theorem problem32_local [IsLocalRing B]
    (hr : Function.Bijective (algebraMap K (IsLocalRing.ResidueField B)))
    (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A] :
    IsSheafyRing (CompletedTensor K A B) := by
  obtain ⟨d,hd⟩ := finite_local_split_of_residue K B hr
  apply SplitNil.base_change_sheafy K A B d (fun x => by rw [hd]; rfl)
  exact stable_of_equiv (CompletedTensor.rightUnitor K A)
    (CompletedTensor.continuous_rightUnitor K A) (CompletedTensor.continuous_rightUnitor_symm K A)
    (Step.stable p A)

/-- Every finite K-algebra, without a reducedness or locality assumption. -/
theorem problem32_finite [IsAlgClosed K] (p : ℕ) [Fact p.Prime]
    [IsPerfectoidTateRing p A] : IsSheafyRing (CompletedTensor K A B) := by
  obtain ⟨ι,hι,i,r,hr,hn⟩ := artin_split K B
  obtain ⟨d,hd⟩ := split_coordinates i r hr hn
  have : IsTateRing (ι → K) := IsTateRing.of_isModuleTopology (A := K)
  have := IsAdicHom.of_isTateRing (continuous_algebraMap K (ι → K))
  exact SplitNil.base_change_sheafy K A B d (fun x => by rw [hd]; exact i.commutes x)
    (NilTensor.pi_stable K A ι p)

/-- Split finite projective nilpotent thickenings of polydiscs, in all
characteristics. The splitting and the dual family are over the polydisc. -/
theorem problem32_thickened_polydisc
    (L : Type) [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
    (R : Type) [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]
    [IsTateRing R] [NormedAlgebra L R] (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p R]
    (S : Type) [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [IsTateRing S]
    [Algebra L S] [IsAdicHom (algebraMap L S)] (n : ℕ)
    {ι : Type} [Fintype ι] (d : SplitNil (restrictedMvPowerSeriesCompletion n L) S ι)
    (hc : ∀ x, d.inc (algebraMap L _ x) = algebraMap L S x) :
    letI := tensorDiscAdic L R
    IsSheafyRing (CompletedTensor L R S) := by
  let _ := tensorDiscAdic L R
  exact SplitNil.base_change_sheafy L R S d hc (problem32_polydisc_all (A := R) L p n).1

end LocalPerfectoid.ScottishBook
