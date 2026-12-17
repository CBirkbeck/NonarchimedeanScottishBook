module

public import LocalPerfectoid.Questions.Q30.Rational
public import Mathlib.Topology.Algebra.UniformRing

/-! # Passing from the coefficient ring to analytic germs

The norm estimates are only needed on a dense ring. In particular, one
does not have to assume any derivatives or horizontal estimates on
the completion.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty
open TauCeti TauCeti.ValuationSpectrum TauCeti.Huber Filter Topology TrivSqZeroExt

variable {B R K A : Type} [NormedCommRing B] [NormOneClass B] [NormedCommRing R]
  [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [NormedCommRing A] [IsTateRing A]

theorem Coordinates.dense_not_noetherian (G : Coordinates B R K)
    (ι : B →+* A) (hi : IsUniformInducing ι) (hd : DenseRange ι)
    (P : PairOfDefinition A) {Ap : Subring A}
    (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a) :
    ∃ (ρ : A →+* K) (hc : Continuous ρ), ρ.comp ι = G.ρ ∧
      ¬IsNoetherianRing ((presentationLimitPresheafInCommRingCat P Ap).stalk
        (point hAp ρ hc)) := by
  have hρ := uniformContinuous_of_continuousAt_zero G.ρ G.continuous_scalar.continuousAt
  let ρ := IsDenseInducing.extendRingHom hi hd hρ
  have hc : Continuous ρ := (uniformContinuous_uniformly_extend hi hd hρ).continuous
  have he (x : B) : ρ (ι x) = G.ρ x := IsDenseInducing.extendRingHom_eq hi hd hρ x
  let L (j : ℕ) := dualHom G.ρ (G.d j) (G.leibniz j)
  have hl (j : ℕ) : UniformContinuous (L j) :=
    hρ.prodMk (uniformContinuous_of_continuousAt_zero _ (G.continuous_deriv j).continuousAt)
  let l (j : ℕ) := IsDenseInducing.extendRingHom hi hd (hl j)
  have lc (j : ℕ) : Continuous (l j) := (uniformContinuous_uniformly_extend hi hd (hl j)).continuous
  have le (j : ℕ) (x : B) : l j (ι x) = L j x := IsDenseInducing.extendRingHom_eq hi hd (hl j) x
  have lf (j : ℕ) (x : A) : (l j x).fst = ρ x := by
    apply congrFun (hd.equalizer (TrivSqZeroExt.continuous_fst.comp (lc j)) hc ?_) x
    funext b
    change (l j (ι b)).fst = ρ (ι b)
    rw [le, he]
    rfl
  let d (j : ℕ) := (sndHom K K).toAddMonoidHom.comp (l j).toAddMonoidHom
  have de (j : ℕ) (x : B) : d j (ι x) = G.d j x := by
    change (l j (ι x)).snd = _
    rw [le]
    rfl
  refine ⟨ρ, hc, RingHom.ext he, nonnoetherian_stalk_of_derivations P hAp ρ hc d
    (fun j ↦ TrivSqZeroExt.continuous_snd.comp (lc j)) ?_ (fun i ↦ ι (G.u i)) ?_
    (fun i n ↦ ι (G.z i n)) (fun i n ↦ ι (G.h i n)) ?_ ?_ ?_ ?_ ?_⟩
  · intro j x y
    change (l j (x * y)).snd = _
    rw [map_mul]
    change (l j x).fst * (l j y).snd + (l j x).snd * (l j y).fst = _
    rw [lf, lf, mul_comm _ (ρ y)]
    rfl
  · intro i
    rw [he]
    exact G.unitDisc i
  · intro i
    have t := (hi.uniformContinuous.continuous.tendsto 0).comp (G.null i)
    rw [map_zero] at t
    exact t
  · intro i n
    rw [← map_sub, G.difference_chart, map_mul, map_pow]
  · intro i
    simp only [he]
    exact G.scalar_limit i
  · intro i n
    rw [de, G.d_z, ite_eq_left rfl]
  · intro i j hij n
    rw [de, G.d_z, ite_eq_right hij.ne]

omit [NormOneClass B] [CompleteSpace K] [IsUltrametricDist K] in
/-- In positive characteristic the discrepancy between the scalar norm and
the graph norm forces nonuniformity, even inside an isometric overring. -/
theorem Coordinates.not_uniform_of_isometry (G : Coordinates B R K)
    (p : ℕ) [Fact p.Prime] [CharP K p] (ι : B →+* A) (hi : Isometry ι) :
    ¬IsUniform A := by
  have hp := (Fact.out : p.Prime).pos
  have hn (x : B) : ‖ι x‖ = ‖x‖ := by
    simpa only [map_zero, dist_zero_right] using hi.dist_eq x 0
  intro hu
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨C, hC⟩ := hπ.isBounded_iff_forall_norm_le.mp hu.isBounded_setOf_isPowerBounded
  obtain ⟨n, hn'⟩ := G.unbounded 0 C
  rw [← hn] at hn'
  apply hn'.not_ge
  apply hC
  apply IsPowerBounded.of_pow hp.ne'
  apply IsPowerBounded.of_norm_le_one
  rw [← map_pow, hn]
  refine (G.horizontal _ ?_).trans ?_
  · intro j
    change (dualHom G.ρ (G.d j) (G.leibniz j) (G.v 0 n ^ p)).snd = 0
    rw [map_pow, snd_pow, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul]
  · rw [map_pow]
    exact (norm_pow_le' _ hp).trans (pow_le_one₀ (norm_nonneg _) (G.bounded 0 n))

namespace Rational
open MvPolynomial

/-- The remaining independent variables can be used for the auxiliary
corrections in the annulus construction. -/
abbrev Vars (I : Type) := (ℕ × ℕ) ⊕ I

variable {F I : Type} [Field F]

def weight (W : ℕ → K) (extra : ℕ → I → K) (j : ℕ) : Vars I → K
  | .inl (i, n) => if i = j then (W i ^ n)⁻¹ else 0
  | .inr a => extra j a

/-- Norm estimates on the coefficient ring, with a chosen evaluation
of the rational functions. There is no derivation among the inputs. -/
structure Bounds (B R F I K : Type) [NormedCommRing B] [NormedCommRing R]
    [Field F] [NontriviallyNormedField K] where
  f : B →+* RatField (Vars I) F
  r : RatField (Vars I) F →+* K
  e : B →+* R
  π : B
  u : ℕ → B
  v : ℕ → ℕ → B
  extra : ℕ → I → K
  small : ‖π‖ < 1
  unitDisc : ∀ i, ‖r (f (u i))‖ ≤ 1
  nonzero : ∀ i, r (f (π * u i)) ≠ 0
  ground : ∀ i, ∃ a : F, f (π * u i) =
    algebraMap _ (RatField (Vars I) F) (C a : MvPolynomial (Vars I) F)
  variable_eq : ∀ i n, f (v i n) =
    algebraMap _ (RatField (Vars I) F) (X (.inl (i, n)) : MvPolynomial (Vars I) F)
  bounded : ∀ i n, ‖e (v i n)‖ ≤ 1
  scalar_le : ∀ x, ‖r (f x)‖ ≤ ‖e x‖
  ordinary_le : ∀ x, ‖e x‖ ≤ ‖x‖
  tangent_le : ∀ j x, ‖diff r (weight (fun i ↦ r (f (π * u i))) extra j) (f x)‖ ≤ ‖x‖
  horizontal : ∀ x, (∀ j, diff r (weight (fun i ↦ r (f (π * u i))) extra j) (f x) = 0) →
    ‖x‖ ≤ ‖e x‖

def Bounds.coordinates (H : Bounds B R F I K) : Coordinates B R K where
  e := H.e
  ρ := H.r.comp H.f
  d j := (diff H.r (weight (fun i ↦ H.r (H.f (H.π * H.u i))) H.extra j)).comp
    H.f.toAddMonoidHom
  leibniz j x y := by
    change diff H.r _ (H.f (x * y)) = _
    rw [map_mul H.f x y, leibniz]
    rfl
  scalar_le := H.scalar_le
  ordinary_le := H.ordinary_le
  deriv_le := H.tangent_le
  horizontal := H.horizontal
  π := H.π
  small := H.small
  u := H.u
  unitDisc := H.unitDisc
  constant i j := by
    obtain ⟨a, ha⟩ := H.ground i
    change diff H.r _ (H.f (H.π * H.u i)) = _
    rw [ha, diff_C]
  v := H.v
  bounded := H.bounded
  diagonal i n := by
    change diff H.r _ (H.f (H.v i n)) * H.r (H.f (H.π * H.u i)) ^ n = _
    rw [H.variable_eq, diff_X, weight, ite_eq_left rfl, inv_mul_cancel₀
      (pow_ne_zero _ (H.nonzero i))]
  offDiag i j n hij := by
    change diff H.r _ (H.f (H.v i n)) = _
    rw [H.variable_eq, diff_X, weight, ite_eq_right hij]

/-- The norm and density hypotheses suffice on their own to produce the
analytic obstruction. Strong noetherianity of the ambient ring would be
an additional assertion. -/
theorem Bounds.nonnoetherian_stalk (H : Bounds B R F I K)
    (ι : B →+* A) (hi : IsUniformInducing ι) (hd : DenseRange ι)
    (P : PairOfDefinition A) {Ap : Subring A}
    (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a) :
    ∃ (ρ : A →+* K) (hc : Continuous ρ), ρ.comp ι = H.r.comp H.f ∧
      ¬IsNoetherianRing ((presentationLimitPresheafInCommRingCat P Ap).stalk
        (point hAp ρ hc)) :=
  H.coordinates.dense_not_noetherian ι hi hd P hAp

end Rational
end ScottishThirty
end
