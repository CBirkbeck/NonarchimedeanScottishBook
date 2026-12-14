module

public import TauCeti.RingTheory.Huber.TateGauge.Spectral.Topology
public import TauCeti.RingTheory.Huber.TateGauge.Normed

/-!
# A power-multiplicative norm for each new uniform term

After a Laurent step the completed rings come with a uniformity rather
than a specified norm. We use the spectral topology comparison to put a
norm on the *same* ring with the *same* uniformity, including the zero
ring. This lets the next step use the graph estimate without any
hypothesis on the quotient norm.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Graph

open TauCeti.Huber Filter Topology
open scoped Uniformity
variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [T2Space A] [IsTateRing A] [IsUniform A] (d : TateNormDatum A)

omit [T2Space A] [IsUniformAddGroup A] in
theorem basis_spectral :
    (𝓝 (0 : A)).HasBasis (fun ε : ℝ => 0 < ε) fun ε => {x | spectralSeminorm d x < ε} := by
  have hi := (SpectralTop.isHomeomorph_toSpectralTop_iff (A := A)).mpr inferInstance
  rw [hi.isInducing.nhds_eq_comap, map_zero]
  simpa only [Set.preimage_image_eq _ (toSpectralTop A).injective] using
    (SpectralTop.hasBasis_nhds_zero_spectralSeminorm d).comap (toSpectralTop A)

def spectralRingNorm : RingNorm A :=
  { spectralSeminorm d with
    eq_zero_of_map_eq_zero' := fun x hx => by
      by_contra hn
      have h : {x}ᶜ ∈ 𝓝 (0 : A) :=
        isClosed_singleton.isOpen_compl.mem_nhds (by simpa using Ne.symm hn)
      obtain ⟨ε,hε,hsub⟩ := (basis_spectral d).mem_iff.mp h
      exact hsub (show spectralSeminorm d x < ε from lt_of_eq_of_lt hx hε) (Set.mem_singleton x) }

theorem uniformity_spectral :
    𝓤 A = @uniformity A (spectralRingNorm d).toNormedRing.toUniformSpace := by
  let n := (spectralRingNorm d).toNormedRing
  have hd (x y : A) : @dist A n.toDist x y = spectralSeminorm d (-x + y) := rfl
  refine (basis_spectral d).uniformity_of_nhds_zero.eq_of_same_basis
    ((@Metric.uniformity_basis_dist A n.toPseudoMetricSpace).congr (fun _ => Iff.rfl) ?_)
  intro ε _
  ext p
  simp only [Set.mem_ofPred_eq, hd, sub_eq_neg_add]

abbrev spectralModel : NormedCommRing A :=
  { (spectralRingNorm d).toNormedRing, ‹CommRing A› with
    toMetricSpace := (spectralRingNorm d).toNormedRing.toMetricSpace.replaceUniformity
      (uniformity_spectral d) }

theorem ultra_spectral : letI := spectralModel d; IsUltrametricDist A := by
  have h := isNonarchimedean_spectralSeminorm d
  let := spectralModel d
  exact IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm h

theorem pow_spectral : letI := spectralModel d; IsPowMul (norm : A → ℝ) :=
  isPowMul_spectralSeminorm d

end ScottishBook.Question02.Graph
end
end
