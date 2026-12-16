module
public import LocalPerfectoid.Questions.Q20.RegionAssembly

/-! # All base gluing estimates for arbitrary monotone shell exponents -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Regions
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open ScottishNine.LaurentTree TauCeti.Perfectoid ScottishNine.Laurent
open scoped TauCeti.TopCommRingCat

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 280000

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T2Space A] [IsTateRing A] {P : PairOfDefinition A}
    (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    {c : ℝ} (hc : 0 < c) (hc' : c < 1)

variable (P : PairOfDefinition A) (π : Aˣ) (d : A) (n : ℕ → ℕ)
    (hπ : IsTopologicallyNilpotent (π:A)) (hn : Monotone n)

/-- The actual Laurent annuli and the closed reduced quotient supply the
base gluing data with the uniform bound c⁻², including empty pieces. -/
def cuts :
    letI := normA p π hπ hc hc'
    letI := normZ p π hπ hc hc' d
    letI := normU p hc hc' P π d n hπ
    letI := normV p hc hc' P π d n hπ
    letI := normE p hc hc' P π d n hπ
    letI := normF p hc hc' P π d n hπ
    BaseCuts (U P π d n) (V P π d n) (a P π d n) (z d)
      (L P π d n hπ hn) (R P π d n hπ hn) (c⁻¹^2) := by
  letI := normA p π hπ hc hc'
  letI := normZ p π hπ hc hc' d
  letI := normU p hc hc' P π d n hπ
  letI := normV p hc hc' P π d n hπ
  letI := normE p hc hc' P π d n hπ
  letI := normF p hc hc' P π d n hπ
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  choose b hb hb' using boundary_exists p hc hc' P π d n hπ
  refine baseCuts p (finitePrefix p hc hc' P π d n hπ hn)
    (fromTail P π d n hπ hn) b (fun i ↦ res (edge_inner P π d (n i)))
    (fun i j h ↦ res_le p π hπ hc hc' (outer_open ..) (annulus_open ..)
      (part P π d n hπ hn h))
    (fun i j h ↦ res_le p π hπ hc hc' (inner_open ..) (annulus_open ..)
      (tail P π d n hπ hn h))
    hb' (fun i ↦ res_le p π hπ hc hc' (annulus_open ..) (edge_open ..)
      (left P π d n hπ hn i))
    (fun i ↦ sectionMap (inner P π d (n i))) (fun i ↦ sectionMap (outer P π d (n i)))
    (fun i j h x ↦ (res_apply (tail P π d n hπ hn h) x).symm)
    (fun i x ↦ (DFunLike.congr_fun (hb i) x).symm)
    (fun i j h x ↦ (res_apply (part P π d n hπ hn h) x).symm)
    ?_ (fun i ↦ ratio π d (n i))
    (fun i ↦ (base_inside P π d (n i)).2.1) (fun i ↦ (base_exterior P π d (n i)).2.1)
    (fun i ↦ by rw [res_sectionMap]; exact base_overlap ..)
    (π:A) hπ hc hc'
    (fun i ↦ gauge_scale p π hπ hc hc' _ (outer_open P π d (n i)))
    (fun i ↦ gauge_scale p π hπ hc hc' _ (inner_open P π d (n i)))
    (fun i ↦ gauge_scale p π hπ hc hc' _ (edge_open P π d (n i)))
    (fun i ↦ rfl) (fun i ↦ rfl) (fun i ↦ res_apply (edge_inner P π d (n i)) _)
    (fun i ↦ gauge_pow p π hπ hc hc' _ (outer_open P π d (n i)))
    (fun i ↦ gauge_pow p π hπ hc hc' _ (inner_open P π d (n i)))
    (fun i ↦ gauge_pow p π hπ hc hc' _ (edge_open P π d (n i)))
  intro i
  change StrictCut _ _ _
    ((res (left P π d n hπ hn i)).comp (res (part P π d n hπ hn (i := i) le_rfl)))
  rw [res_comp]
  exact base_cut P π d (n i)

end ScottishTwenty.Shell.Regions
end
