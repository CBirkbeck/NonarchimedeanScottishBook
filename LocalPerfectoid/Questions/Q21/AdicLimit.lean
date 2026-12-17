module

public import LocalPerfectoid.Questions.Q21.PointLift
public import LocalPerfectoid.Questions.Q21.Sections
public import LocalPerfectoid.Questions.Q21.Geometric
public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.Basic

/-! # The tilde-limit comparison for the finite étale tower

We construct the cone in adic spaces. On the underlying spectra
it gives a homeomorphism to the inverse limit. The comparison
on rational opens uses dense images of actual sections, for any
compatible choices of presentations and arbitrarily late stages.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.Gauss

open TauCeti TauCeti.Huber TauCeti.AdicSpace CategoryTheory Tilde

section Maps
variable {R S : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R]
    [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [IsTateRing S]

abbrev pbPair (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R] :
    TauCeti.Huber.Pair R := ⟨powerBoundedSubring R, isRingOfIntegralElements_powerBoundedSubring R⟩

theorem pb_eq : pbPair R = Pair.powerBounded R := by
  apply Pair.ext
  exact Pair.powerBounded_plus.symm

def pbHom (f : R →+* S) (hf : Continuous f) :
    (pbPair R).Hom (pbPair S) where
  toRingHom := f
  continuous_toRingHom := hf
  map_mem_plus := plus hf

abbrev chart (R : Type) [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] (h : IsSheafyRing R) :=
  ofPair (pbPair R)
    (h.isSheafyForEveryPresentation (isRingOfIntegralElements_powerBoundedSubring R))

abbrev identify (R : Type) [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] (h : IsSheafyRing R) :
    (chart R h).obj ≃ₜ Space R :=
  ofPairHomeomorph (pbPair R)
    (h.isSheafyForEveryPresentation (isRingOfIntegralElements_powerBoundedSubring R))

end Maps

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (p : ℕ) (c : K) [Fact p.Prime] [Fact (‖c‖ < 1)]

abbrev finiteChart (i : ℕ) := chart (D p c i) (stablySheafy_D p c i).isSheafyRing

def stageMap (i j : ℕ) (h : i ≤ j) : finiteChart p c j ⟶ finiteChart p c i :=
  comapOfPair _ _ (pbHom (incl p c i j h) (incl_continuous p c i j h))

def projection (h : IsSheafyRing (A p c)) (i : ℕ) :
    chart (A p c) h ⟶ finiteChart p c i :=
  comapOfPair _ _ (pbHom (inclA p c i) (inclA_continuous p c i))

theorem projection_comp (h : IsSheafyRing (A p c)) (i j : ℕ) (hij : i ≤ j) :
    projection p c h j ≫ stageMap p c i j hij = projection p c h i := by
  have he : (pbHom (inclA p c j) (inclA_continuous p c j)).comp
      (pbHom (incl p c i j hij) (incl_continuous p c i j hij)) =
      pbHom (inclA p c i) (inclA_continuous p c i) := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp]
    exact incl_compat p c i j hij
  rw [projection, stageMap, ← comapOfPair_comp, he]
  rfl

variable [CharP K p] [PerfectRing K p]

omit [CompleteSpace K] [PerfectRing K p] in
theorem transition_etale (s : K) (hs : IsUnit s) (he : c = s ^ p) (i : ℕ) :
    (pbHom (incl p c i (i + 1) (Nat.le_succ i))
      (incl_continuous p c i (i + 1) (Nat.le_succ i))).IsFiniteEtale := by
  have witness : ∃ f : (pbPair (D p c i)).Hom (pbPair (D p c (i + 1))),
      f.toRingHom = incl p c i (i + 1) (Nat.le_succ i) ∧ f.IsFiniteEtale := by
    rw [pb_eq, pb_eq]
    exact full_pairs p c i s hs he
  obtain ⟨f, hf, h⟩ := witness
  have ht : f = pbHom (incl p c i (i + 1) (Nat.le_succ i))
      (incl_continuous p c i (i + 1) (Nat.le_succ i)) := Pair.Hom.ext hf
  rwa [ht] at h

/-- The topological comparison uses the maps of the adic cone.
All projections are surjective. Sections of the finite stages are
dense on every rational open of the limit. -/
theorem tilde_limit (s : K) (hs : IsPseudoUniformizer s) (he : c = s ^ p) :
    let h := (sheafy_limit p c s hs he).1
    (∃ e : (chart (A p c) h).obj ≃ₜ Compatible (incl p c) (incl_continuous p c),
      ∀ x i, (e x).val i =
        identify _ (stablySheafy_D p c i).isSheafyRing ((projection p c h i).hom.base x)) ∧
    (∀ i, Function.Surjective (projection p c h i).hom.base) ∧
    Descends (inclA p c) (inclA_embedding p c) ∧
    (letI := stable_limit p c s hs he
     DenseSections (inclA p c) (inclA_embedding p c) ∧
       DensePullbacks (inclA p c) (inclA_embedding p c) (incl p c) (incl_continuous p c)) := by
  intro h
  obtain ⟨⟨e, he'⟩, hd⟩ := limit_comparison p c
  have hh (x : (chart (A p c) h).obj) (i : ℕ) :
      identify _ (stablySheafy_D p c i).isSheafyRing ((projection p c h i).hom.base x) =
        pull (inclA p c i) (inclA_continuous p c i) (identify _ h x) := by
      rw [projection, identify, ofPairHomeomorph_comapOfPair_apply]
      apply Subtype.ext
      rw [Pair.Hom.spaComap_val, pull, ValuationSpectrum.spaComap_val]
      rfl
  refine ⟨⟨(identify _ h).trans e, fun x i ↦ (he' _ _).trans (hh x i).symm⟩, ?_, hd,
    dense_limit p c s hs he, dense_pullbacks_limit p c s hs he⟩
  intro i y
  let f := identify _ (stablySheafy_D p c i).isSheafyRing
  obtain ⟨z, hz⟩ := limit_surjective p c s hs.isUnit he i (f y)
  obtain ⟨x, rfl⟩ := (identify _ h).surjective z
  exact ⟨x, f.injective ((hh x i).trans hz)⟩

end ScottishTwentyOne.Gauss
end
