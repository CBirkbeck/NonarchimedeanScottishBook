module

public import LocalPerfectoid.Questions.Q32.IndLaur32
public import LocalPerfectoid.Questions.Q32.IndDiff32

/-!
# Strict multiplication after translations

Local estimates from finite differences on annuli descend along closed
Laurent embeddings. The estimates concern elements of the original ring
throughout, so no translations on the Laurent pieces are required.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.ScottishBook.IndLaur32
open Topology Filter TauCeti.Huber TauCeti.Perfectoid Polynomial
open Desc32 SplitNil LocalPerfectoid.Sparse

variable {E : Type} [CommRing E] [UniformSpace E]

private def Control (R : Subring E) (x : E) {W : Type} [CommRing W] [UniformSpace W]
    (j : E →+* W) : Prop :=
  ∀ U ∈ 𝓝 (0 : W), ∃ V ∈ 𝓝 (0 : E), ∀ z ∈ R, x * z ∈ V → j z ∈ U

private theorem control_step (R : Subring E) (x : E) {W : Type} [CommRing W] [UniformSpace W]
    [IsTopologicalRing W] (j : E →+* W) (hc : AllLaurentClosed W)
    (Q : PairOfDefinition W) (a : W)
    (h₁ : Control R x (((pos a).ι Q).comp j))
    (h₂ : Control R x (((neg a).ι Q).comp j)) : Control R x j := by
  let g := ((pos a).ι Q).prod ((neg a).ι Q)
  have hg : IsInducing g := (hc Q a ((neg a).hden Q)).isInducing
  intro U hU
  rw [hg.nhds_eq_comap,map_zero] at hU
  obtain ⟨V,hV,hVU⟩ := mem_comap.mp hU
  obtain ⟨U₁,hu₁,U₂,hu₂,hsub⟩ := mem_nhds_prod_iff.mp hV
  obtain ⟨V₁,hv₁,he₁⟩ := h₁ U₁ hu₁
  obtain ⟨V₂,hv₂,he₂⟩ := h₂ U₂ hu₂
  exact ⟨V₁ ∩ V₂,inter_mem hv₁ hv₂,fun z hz h => hVU
    (show g (j z) ∈ V from hsub ⟨he₁ z hz h.1,he₂ z hz h.2⟩)⟩

/-- Translation by sufficiently small scalars with a uniform difference
estimate gives a closed embedding for multiplication by the constant term.
The coefficients of the monic polynomial need not be power bounded. -/
theorem strict (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]
    {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E]
    [IsTateRing E] [CompleteSpace E] [T2Space E]
    (hc : ∀ {W : Type} [CommRing W] [UniformSpace W] [IsTopologicalRing W] [IsTateRing W]
      {j : E →+* W}, Tower (RingHom.id E) j → AllLaurentClosed W)
    (h : K →+* E) (hh : Continuous h) (f : E[X]) (hf : f.Monic)
    (R : Subring E) (ho : IsOpen (R : Set E)) (hb : IsBounded (R : Set E))
    (π : Eˣ) (hp : IsTopologicallyNilpotent (π:E)) (ε : ℝ) (he : 0 < ε)
    (ha : ∀ d : K, ‖d‖ < ε → ∃ φ : E →+* E, Continuous φ ∧ φ π = π ∧
      (∀ z ∈ R, ∃ y ∈ R, z - φ z = (π:E) * y) ∧
      ∀ a : K, φ (f.eval (h a)) = f.eval (h (a+d))) :
    IsClosedEmbedding (fun z : E => f.eval 0 * z) := by
  let g : K → E := fun a => f.eval (h a)
  have h0 : f.eval 0 = g 0 := by simp [g]
  rw [h0]
  apply IndDiff32.strict R ho hb π hp (g 0)
  change Control R (g 0) (RingHom.id E)
  apply test (@Control E _ _ R (g 0)) h hh f hf ε he
  · intro W _ _ _ _ j _ ht Q x
    exact control_step R (g 0) j (hc ht) Q x
  · intro W _ _ _ _ j hj _ r s hr hrs hs hu
    obtain ⟨δ,hm,hδ⟩ := shifts K p hr hrs
    exact IndDiff32.bound R hb π hp g j hj r s δ hδ hm
      (fun d _ hd => ha d (hd.trans_le hs)) hu

end LocalPerfectoid.ScottishBook.IndLaur32
