module

public import LocalPerfectoid.Questions.Q40.GenericFibre

/-! # A perfectoid coefficient ring from finite integral charts -/

@[expose] public section
noncomputable section
namespace ScottishForty.GoodReduction
open TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace ScottishFive
open scoped nonZeroDivisors

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [IsUniform B] [CompleteSpace B] [T2Space B]
    (p : ℕ) (hb : IsPseudoUniformizer (p : B))

include hb in
omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] in
private theorem continuous_generic {L : Type} [CommRing L] (g : TateModel p L →+* B)
    (hg : ∀ a : L, IsPowerBounded (g (algebraMap L _ a))) : Continuous g := by
  obtain ⟨P,hP⟩ := isUniform_iff_exists_pairOfDefinition_ringOfDefinition_eq.mp
    (inferInstance : IsUniform B)
  have h := hb.hasBasis_nhds_zero P
  rw [hP] at h
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt,map_zero]
  apply ((TateModel.range_basis p L).tendsto_iff h).mpr
  intro n _
  refine ⟨n,trivial,?_⟩
  rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
  exact ⟨_,mem_powerBoundedSubring.mpr (hg a),by rw [map_mul,map_pow,map_natCast];rfl⟩

variable {D : ℕ → Type} [∀ n, CommRing (D n)] (σ : ∀ i j : ℕ, i ≤ j → D i →+* D j)
    [DirectedSystem D (σ · · ·)]

local notation "L" => DirectLimit D σ

include hb in
/-- Construct the coefficient map without assuming any maps out of completed rings.
The range contains all fractions of the finite-stage coefficients by powers of p. -/
theorem coefficient_map (φ : ∀ i, D i →+* B)
    (hφ : ∀ i j h x, φ j (σ i j h x) = φ i x) (hu : ∀ i x, IsPowerBounded (φ i x)) :
    ∃ ρ : Completion (TateModel p L) →+* B, Continuous ρ ∧
      ∀ i (x : D i) (k : ℕ) (y : B), (p : B)^k*y = φ i x → y ∈ ρ.range := by
  let F := DirectLimit.Ring.lift D σ B φ hφ
  have hF : IsUnit (F (p:L)) := by rw [map_natCast]; exact hb.isUnit
  let g : TateModel p L →+* B := IsLocalization.Away.lift (p:L) hF
  have hg (i) (a : D i) :
      g (algebraMap L _ (DirectLimit.Ring.of D σ i a)) = φ i a := by
    rw [show g = _ from rfl,IsLocalization.Away.lift_eq]
    exact DirectLimit.Ring.lift_of B φ hφ i a
  have hc : Continuous g := by
    apply continuous_generic p hb
    intro a
    obtain ⟨i,b,he⟩ := DirectLimit.exists_eq_mk σ a
    change a = DirectLimit.Ring.of D σ i b at he
    rw [he,hg]
    exact hu i b
  let ρ := Completion.extensionHom g hc
  refine ⟨ρ, Completion.continuous_extension,?_⟩
  intro i x k y hy
  let w : TateModel p L := algebraMap L _ (DirectLimit.Ring.of D σ i x)
  have hw : ρ w = φ i x := (Completion.extensionHom_coe g hc w).trans (hg i x)
  have hp : IsUnit (p : TateModel p L) := by
    rw [← map_natCast (algebraMap L (TateModel p L))]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨a,ha⟩ := (hp.pow k).dvd (a := w)
  refine ⟨↑a,(hb.isUnit.pow k).mul_left_cancel ?_⟩
  rw [hy,←hw,ha]
  change _ = ρ (Completion.coeRingHom _)
  rw [map_mul,map_pow,map_natCast,map_mul,map_pow,map_natCast]
  rfl

end ScottishForty.GoodReduction
end
