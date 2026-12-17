module
public import LocalPerfectoid.Questions.Q18.SpectralAscent
public import LocalPerfectoid.Questions.Q18.OrbitMaps

/-! # Equivalence of monodromy and frame tests over any connected Tate base -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Frames

open TauCeti CategoryTheory AlgebraicGeometry Opposite PreGaloisCategory
open TauCeti.Huber FiniteEtaleScheme Matrix Affinoid
open scoped FintypeCatDiscrete

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000

variable {A Ω : Type} [CommRing A] [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))]
    {p d : ℕ} [Fact p.Prime]
    (ρ : Aut (fiber x) →* GL (Fin d) ℤ_[p])
    (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))

variable [UniformSpace A] [IsTopologicalRing A]
    [IsTateRing A]

open TauCeti.Perfectoid
variable {π : A} (hπ : IsPseudoUniformizer π)

abbrev KernelTotal := Successive.SpectralTotal (orbitStep x ρ hc)
    (fun n ↦ orbitRestriction_epi x ρ hc n _ _) hπ

/-- The kernel tower and the full frame tower have equivalent
perfectoidness even for nonuniform Tate rings. -/
theorem kernel_iff_frames :
    IsPerfectoidTateRing p (KernelTotal x ρ hc hπ) ↔
      IsPerfectoidTateRing p (Total x ρ hc hπ) := by
  let f := orbitStep x ρ hc
  let t := fullStep x ρ hc
  have ef : ∀ n, Epi (f n).op := fun n ↦ orbitRestriction_epi x ρ hc n _ _
  have et : ∀ n, Epi (t n).op := fun n ↦ by unfold t fullStep; infer_instance
  have e : IsPerfectoidTateRing p (KernelTotal x ρ hc hπ) ↔
      IsPerfectoidTateRing p (Successive.SpectralTotal t et hπ) :=
    ⟨Successive.spectral_ascent f ef hπ t et (fromOrbit x ρ hc) (fromOrbit_step x ρ hc) p,
      Successive.spectral_ascent t et hπ f ef (toOrbit x ρ hc) (toOrbit_step x ρ hc) p⟩
  have eq : Successive.ringMap t = map x ρ hc := by
    funext i j h
    unfold t Successive.ringMap map
    rw [fullStep_seq]
  refine e.trans ((Analytic.uniform_trace_iff (Successive.ringMap t)
    (Successive.embedding_epi t et) (Successive.first_unit (B := cover x ρ hc) hπ) p).trans ?_)
  refine Iff.trans ?_ (uniform_trace_iff x ρ hc hπ).symm
  have eu : Analytic.uniformMap (Successive.ringMap t) (Successive.embedding_epi t et) =
      Analytic.uniformMap (map x ρ hc) (embedding x ρ hc) := by
    funext i j h
    apply Uniformization.ringHom_ext (Uniformization.continuous_lift _ _)
      (Uniformization.continuous_lift _ _)
    rw [Uniformization.lift_comp_toUniformization,Uniformization.lift_comp_toUniformization,eq]
  rw [eu]

end ScottishEighteen.Frames
end
