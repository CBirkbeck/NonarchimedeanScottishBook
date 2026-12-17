module
public import LocalPerfectoid.Questions.Q30.GraphStalk

/-! # Constructing the tests from the ordinary coefficient ring
Only the ordinary annulus needs a dense subring. All the analytic maps on
the completed graph follow from pointwise estimates at the inner tests.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Graph
open Rational MvPolynomial TauCeti.Huber TauCeti.ValuationSpectrum Filter Topology

structure Ordinary (R K F I : Type) [NormedCommRing R] [NontriviallyNormedField K] [Field F] where
  B : Subring R
  dense : Dense (B : Set R)
  ev : R →+* K
  inj : Function.Injective ev
  bound : ∀ x, ‖ev x‖ ≤ ‖x‖
  S : ℕ → Type
  [field : ∀ i, NontriviallyNormedField (S i)]
  [complete : ∀ i, CompleteSpace (S i)]
  res : ∀ i, R →+* S i
  faithful : ∀ i, Function.Injective (res i)
  cont : ∀ i, Continuous (res i)
  rat : B →+* RatField (Vars I) F
  inner : ∀ i, RatField (Vars I) F →+* S i
  compat : ∀ i (a : B), inner i (rat a) = res i a
  π : B
  u : ℕ → B
  v : ℕ → ℕ → B
  unit : IsUnit (π : R)
  small : ‖(π : R)‖ < 1
  invertible : ∀ i, IsUnit ((π : R) * (u i : R))
  disc : ∀ i, ‖ev (u i)‖ ≤ 1
  bounded : ∀ i n, ‖(v i n : R)‖ ≤ 1
  groundπ : ∃ a : F, rat π =
    algebraMap _ (RatField (Vars I) F) (C a : MvPolynomial (Vars I) F)
  ground : ∀ i, ∃ a : F, rat (u i) =
    algebraMap _ (RatField (Vars I) F) (C a : MvPolynomial (Vars I) F)
  var_eq : ∀ i n, rat (v i n) =
    algebraMap _ (RatField (Vars I) F) (X (.inl (i, n)) : MvPolynomial (Vars I) F)
  extra : ∀ i, I → S i
  estimate : ∀ i (a : B), ‖diff (inner i)
    (weight (fun j ↦ res i ((π : R) * (u j : R))) (fun _ ↦ extra i) i) (rat a)‖ ≤ ‖(a : R)‖

attribute [instance] Ordinary.field Ordinary.complete
namespace Ordinary
variable {R K F I : Type} [NormedCommRing R] [NontriviallyNormedField K] [Field F]
    (H : Ordinary R K F I)

def tang (i : ℕ) : H.B →+ H.S i :=
  (diff (H.inner i) (weight (fun j ↦ H.res i ((H.π : R) * (H.u j : R)))
    (fun _ ↦ H.extra i) i)).comp H.rat.toAddMonoidHom

theorem uc (i : ℕ) : UniformContinuous (H.tang i) :=
  uniformContinuous_addMonoidHom_of_continuous
    (AddMonoidHomClass.continuous_of_bound _ 1 (fun a ↦ by rw [one_mul]; exact H.estimate i a))

theorem tang_eq (i : ℕ) (a : H.B) : H.tang i a =
    diff (H.inner i) (weight (fun j ↦ H.res i ((H.π : R) * (H.u j : R)))
    (fun _ ↦ H.extra i) i) (H.rat a) := rfl

theorem ce (i : ℕ) : Continuous (H.dense.extend (H.tang i)) :=
  (uniformContinuous_uniformly_extend isUniformEmbedding_subtypeVal.isUniformInducing
    H.dense.denseRange_subtypeVal (H.uc i)).continuous

def deriv (i : ℕ) : R →+ H.S i where
  toFun := H.dense.extend (H.tang i)
  map_zero' := (H.dense.extend_eq (H.uc i).continuous 0).trans (map_zero _)
  map_add' x y := by
    have h := H.dense.denseRange_subtypeVal
    let g := H.dense.extend (H.tang i)
    refine (h.prodMap h).induction_on (x, y)
      (p := fun z ↦ g (z.1 + z.2) = g z.1 + g z.2) ?_ ?_
    · have hg : Continuous g := H.ce i
      exact isClosed_eq (by fun_prop) (by fun_prop)
    rintro ⟨a, b⟩
    have hge (z : H.B) : g z = H.tang i z := H.dense.extend_eq (H.uc i).continuous z
    change g ((a + b : H.B) : R) = g a + g b
    rw [hge, hge, hge, map_add]

theorem deriv_coe (i : ℕ) (a : H.B) : H.deriv i a = H.tang i a :=
  H.dense.extend_eq (H.uc i).continuous a

theorem continuous_deriv (i : ℕ) : Continuous (H.deriv i) := H.ce i

def tests : Tests R where
  S := H.S
  res := H.res
  d := H.deriv
  inj := H.faithful
  cont := H.cont
  dc := H.continuous_deriv
  rule i x y := by
    have h := H.dense.denseRange_subtypeVal
    refine (h.prodMap h).induction_on (x, y)
      (p := fun z ↦ H.deriv i (z.1 * z.2) =
        H.res i z.1 * H.deriv i z.2 + H.deriv i z.1 * H.res i z.2) ?_ ?_
    · have hd := H.continuous_deriv i
      have hr := H.cont i
      exact isClosed_eq (by fun_prop) (by fun_prop)
    rintro ⟨a, b⟩
    change H.deriv i ((a * b : H.B) : R) = H.res i a * H.deriv i b + H.deriv i a * H.res i b
    rw [deriv_coe, deriv_coe, deriv_coe]
    simp only [tang_eq, map_mul, leibniz, compat]
    rw [mul_comm (H.res i b)]

def inputs : Inputs H.tests K where
  ev := H.ev
  inj := H.inj
  norm := H.bound
  π := H.π
  unit := H.unit
  small := H.small
  dπ j := by
    obtain ⟨a, ha⟩ := H.groundπ
    change H.deriv j H.π = (0 : H.S j)
    rw [deriv_coe]
    simp only [tang_eq, ha, diff_C]
  u i := H.u i
  du i j := by
    obtain ⟨a, ha⟩ := H.ground i
    change H.deriv j (H.u i) = (0 : H.S j)
    rw [deriv_coe]
    simp only [tang_eq, ha, diff_C]
  disc := H.disc
  v i n := H.v i n
  w i n := ↑(((H.invertible i).unit ^ n)⁻¹)
  inv i n := by
    simpa using Units.inv_mul ((H.invertible i).unit ^ n)
  bounded := H.bounded
  dv i n j := by
    change H.deriv j (H.v i n) = if j = i then H.res j _ else (0 : H.S j)
    rw [deriv_coe]
    simp only [tang_eq, H.var_eq, diff_X, weight]
    by_cases e : i = j
    · rw [ite_eq_left e, ite_eq_left e.symm, ← map_pow]
      apply inv_eq_of_mul_eq_one_right
      rw [← map_mul]
      simpa using congrArg (H.res j) (Units.mul_inv ((H.invertible i).unit ^ n))
    rw [ite_eq_right e, ite_eq_right (Ne.symm e)]

variable [IsUltrametricDist R] [NormOneClass R] [CompleteSpace R]
    [CompleteSpace K] [IsUltrametricDist K]

/-- The coefficient estimates alone produce a complete Tate domain, its
injective rank-one evaluation and the nonnoetherian stalk. -/
theorem result (H : Ordinary R K F I) :
    letI := H.inputs.isTate
    CompleteSpace (RingOf H.tests) ∧ IsDomain (RingOf H.tests) ∧
    Function.Injective H.inputs.coordinates.ρ ∧
    ∀ (P : PairOfDefinition (RingOf H.tests)) {Ap : Subring (RingOf H.tests)}
      (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a),
    ¬IsNoetherianRing ((presentationLimitPresheafInCommRingCat P Ap).stalk
      (point hAp H.inputs.coordinates.ρ H.inputs.coordinates.continuous_scalar)) :=
  ⟨inferInstance, Function.Injective.isDomain _ H.inputs.injective, H.inputs.injective,
  H.inputs.stalk⟩

omit [NormOneClass R] [CompleteSpace R] [CompleteSpace K] [IsUltrametricDist K] in
theorem nonuniform (H : Ordinary R K F I) (p : ℕ) [Fact p.Prime] [CharP K p] :
    ¬IsUniform (RingOf H.tests) := by
  have := H.inputs.isTate
  exact H.inputs.coordinates.not_uniform_of_isometry p (RingHom.id _) isometry_id

end Ordinary
end ScottishThirty.Graph
end
