module
public import LocalPerfectoid.Questions.Q30.GraphRing

/-! # Detecting the nonnoetherian stalk on the global graph algebra
The inputs are on the ordinary annulus. There is no density assumption on
its graph lifts and no differentiation on the completed graph to supply. -/

@[expose] public section
noncomputable section
namespace ScottishThirty.Graph
open Filter Topology ZeroAtInftyContinuousMap IsUltrametricDist
open scoped ZeroAtInfty
variable {R : Type} [NormedCommRing R] [IsUltrametricDist R]
local instance : TopologicalSpace (Finset ℕ) := ⊥
local instance : DiscreteTopology (Finset ℕ) := ⟨rfl⟩
variable {G : Tests R}
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum

theorem first_mul (i : ℕ) (x y : RingOf G) :
    atSet {i} (x * y) = scalar G x * atSet {i} y + scalar G y * atSet {i} x := by
  apply G.inj i
  have h (z : RingOf G) : G.res i (atSet {i} z) = G.d i (scalar G z) :=
    test z i ∅ (by simp)
  rw [h, map_mul, G.rule, map_add, map_mul, map_mul, h, h, mul_comm (G.d i _)]

theorem horizontal (x : RingOf G) (hx : ∀ i, atSet {i} x = 0) :
    ‖x‖ = ‖scalar G x‖ := by
  have h (i) : G.d i (scalar G x) = 0 := by
    have he := test x i ∅ (by simp)
    rw [show insert i (∅ : Finset ℕ) = {i} from rfl, hx, map_zero] at he
    exact he.symm
  have he : pure (scalar G x) h = x := scalar_inj rfl
  exact (congrArg norm he).symm.trans (pure_norm _ h)

theorem pure_first (a : R) (ha : ∀ j, G.d j a = 0) (i : ℕ) :
    atSet {i} (pure a ha) = 0 := by
  change (if ({i} : Finset ℕ) = ∅ then a else if ({i} : Finset ℕ) = {0} then (0 : R) else 0) = 0
  simp

omit [IsUltrametricDist R] in
theorem horiz_inverse {a b : R} (h : b * a = 1) (ha : ∀ j, G.d j a = 0) :
    ∀ j, G.d j b = 0 := by
  intro j
  have he := G.rule j b a
  rw [h, d_one, ha, mul_zero, zero_add] at he
  calc
    G.d j b = G.d j b * G.res j (b * a) := by rw [h, map_one, mul_one]
    _ = 0 := by rw [mul_comm b a, map_mul, ← mul_assoc, ← he, zero_mul]

theorem tate {a : R} (hu : IsUnit a) (ha : ∀ j, G.d j a = 0)
    (hs : ‖a‖ < 1) : IsTateRing (RingOf G) := by
  apply IsTateRing.of_isUnit_norm_lt_one (ϖ := pure a ha)
  · obtain ⟨b, hb⟩ := hu.exists_left_inv
    apply isUnit_of_dvd_one
    refine ⟨pure b (horiz_inverse hb ha), scalar_inj ?_⟩
    rw [base_mul]
    exact (mul_comm a b |>.trans hb).symm
  rwa [pure_norm]

/-- One ordinary coefficient for each prescribed inverse power. The
derivatives here take values on the inner tests, not at the outer point. -/
structure Inputs (G : Tests R) (K : Type) [NontriviallyNormedField K] where
  ev : R →+* K
  inj : Function.Injective ev
  norm : ∀ x, ‖ev x‖ ≤ ‖x‖
  π : R
  unit : IsUnit π
  small : ‖π‖ < 1
  dπ : ∀ j, G.d j π = 0
  u : ℕ → R
  du : ∀ i j, G.d j (u i) = 0
  disc : ∀ i, ‖ev (u i)‖ ≤ 1
  v : ℕ → ℕ → R
  w : ℕ → ℕ → R
  inv : ∀ i n, w i n * (π * u i) ^ n = 1
  bounded : ∀ i n, ‖v i n‖ ≤ 1
  dv : ∀ i n j, G.d j (v i n) = if j = i then G.res j (w i n) else 0

variable {K : Type} [NontriviallyNormedField K] (H : Inputs G K)

omit [IsUltrametricDist R] in
theorem Inputs.dw (i n : ℕ) : ∀ j, G.d j (H.w i n) = 0 := by
  apply horiz_inverse (H.inv i n)
  intro j
  induction n with
  | zero => rw [pow_zero, d_one]
  | succ n ih => rw [pow_succ, G.rule, ih, G.rule, H.dπ, H.du]; simp

def Inputs.coordinates : Coordinates (RingOf G) R K where
  e := scalar G
  ρ := H.ev.comp (scalar G)
  d i := H.ev.toAddMonoidHom.comp (atSet {i})
  leibniz i x y := by
    change H.ev (atSet {i} (x * y)) = _
    rw [first_mul, map_add, map_mul, map_mul]
    rfl
  scalar_le _ := H.norm _
  ordinary_le := at_le ∅
  deriv_le i x := (H.norm _).trans (at_le {i} x)
  horizontal x hx := (horizontal x (fun i ↦ H.inj ((hx i).trans (map_zero H.ev).symm))).le
  π := pure H.π H.dπ
  small := (pure_norm _ _).trans_lt H.small
  u i := pure (H.u i) (H.du i)
  unitDisc := H.disc
  constant i j := by
    change H.ev (atSet {j} (pure H.π H.dπ * pure (H.u i) (H.du i))) = _
    rw [first_mul, pure_first, pure_first, mul_zero, mul_zero, zero_add, map_zero]
  v i n := jet i (H.v i n) (H.w i n) (H.dv i n) (H.dw i n)
  bounded := H.bounded
  diagonal i n := by
    have he : atSet {i} (jet i (H.v i n) (H.w i n) (H.dv i n) (H.dw i n)) = H.w i n := by
      apply G.inj i
      exact (test _ i ∅ (by simp)).trans ((H.dv i n i).trans (ite_eq_left rfl))
    change H.ev (atSet {i} _) * H.ev (scalar G (_ * _)) ^ n = 1
    rw [he, map_mul, ← map_pow, ← map_mul]
    exact (congrArg H.ev (H.inv i n)).trans (map_one _)
  offDiag i j n hij := by
    have he : atSet {j} (jet i (H.v i n) (H.w i n) (H.dv i n) (H.dw i n)) = 0 := by
      apply G.inj j
      rw [map_zero]
      exact (test _ j ∅ (by simp)).trans ((H.dv i n j).trans (ite_eq_right hij.symm))
    exact (congrArg H.ev he).trans (map_zero _)

theorem Inputs.injective : Function.Injective H.coordinates.ρ := H.inj.comp scalar_inj

theorem Inputs.isTate (H : Inputs G K) : IsTateRing (RingOf G) := tate H.unit H.dπ H.small

variable [NormOneClass R] [CompleteSpace K] [IsUltrametricDist K]

theorem Inputs.stalk (H : Inputs G K) :
    letI := H.isTate
    ∀ (P : PairOfDefinition (RingOf G)) {Ap : Subring (RingOf G)}
      (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a),
    ¬IsNoetherianRing ((presentationLimitPresheafInCommRingCat P Ap).stalk
      (point hAp H.coordinates.ρ H.coordinates.continuous_scalar)) := by
  let := H.isTate
  exact fun P _ hAp ↦ H.coordinates.not_noetherian P hAp

end ScottishThirty.Graph
end
