import LocalPerfectoid
import TauCeti.RingTheory.MvPowerSeries.Expand
import TauCeti.RingTheory.Perfectoid.Padic

/-!
# The theorems are not vacuous

A theorem says nothing if its hypotheses cannot be satisfied, and a criterion says nothing if
it always gives the same answer. This file applies the conditional theorems to concrete rings
and shows that the criteria and the obstructions take both values.

The counterexamples (Questions 2, 5, 9, 11, 21, 23, 26, 27, 28, 30, 34, 35, 37 and 40) assert
existence, so they cannot hold vacuously. For them we only check that the conditions in their
statements are satisfiable and are not automatic. Question 15 states positive and negative
examples in its challenge file. Question 7 is in a separate project.

`ℂ_[p]` is the completed algebraic closure of `ℚ_[p]`, and `F p` is an algebraically closed
complete field of characteristic `p`.
-/

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum UniformSpace
open scoped ScottishBookTame.Model nonZeroDivisors CategoryTheory NormedField Valued

noncomputable section

namespace NonVacuity

variable (p : ℕ) [Fact p.Prime]

/-! ## The basic predicates -/

/-- An algebraically closed complete field of characteristic `p`. -/
abbrev F := ScottishBookTame.Model.K p

instance : IsPerfectoidField p (F p) :=
  isPerfectoidField_iff_perfectRing.mpr (IsAlgClosed.perfectRing (F p) p)

example : IsPerfectoidTateRing p (F p) ∧ IsPerfectoidTateRing p ℂ_[p] ∧
    ¬ IsPerfectoidTateRing p ℚ_[p] :=
  ⟨inferInstance, inferInstance, not_isPerfectoidTateRing_padic p⟩

theorem isStablyUniform_padicComplex : IsStablyUniform ℂ_[p] :=
  LocalPerfectoid.ScottishBook.Step.stable p ℂ_[p]

/-- The Huber pair of power-bounded elements in `ℂ_[p]`. -/
def padicComplexPair : Pair ℂ_[p] := Pair.powerBounded ℂ_[p]

/-! ## Question 1 -/

example := LocalPerfectoid.ScottishBook.problem1_huber ℚ_[p] (Field.toIsField _) inferInstance

/-! ## Question 2: the two positive statements apply to every perfectoid ring -/

section Question02

open ScottishBook.Question02

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A] (S : Pair A)

theorem hasPerfectoidRationalCover : HasPerfectoidRationalCover p S.plus := by
  refine ⟨1, fun _ ↦ {1}, fun _ ↦ 1, fun _ ↦ by simp, fun P _ ↦ ?_, ?_⟩
  · exact ⟨_, LocalPerfectoid.ScottishBook.Step.rational p ⟨1, {1}, by simp⟩ P⟩
  · ext v
    simp

theorem spaIsPerfectoid : SpaIsPerfectoid p S := by
  have : IsStablyUniform A := LocalPerfectoid.ScottishBook.Step.stable p A
  have hS : IsSheafyForEveryPresentation S.plus :=
    isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements
  exact ⟨hS, fun x ↦ ⟨⊤, ⟨A, _, _, _, _, _, _, _, S, hS, inferInstance,
    ⟨PreAdicSpace.restrictTopIso _⟩⟩, trivial⟩⟩

example : IsPerfectoidTateRing p (F p) :=
  solution.1 p (F p) (powerBoundedPair (F p)) (spaIsPerfectoid p _)

example : IsSheafyForEveryPresentation (powerBoundedPair ℂ_[p]).plus ↔ IsStablyUniform ℂ_[p] :=
  solution.2.2.2.2 p ℂ_[p] (powerBoundedPair ℂ_[p]) (hasPerfectoidRationalCover p _)

end Question02

/-! ## Question 9: ascent with analytic base, and descent -/

theorem rationalSectionsUniform_padicComplex (P : PairOfDefinition ℂ_[p]) :
    LocalPerfectoid.IntegralChoice.RationalSectionsUniform P
      (Pair.finiteAlgebra (padicComplexPair p) ℂ_[p]).plus := by
  have := isStablyUniform_padicComplex p
  refine ScottishNine.problem9_analytic_ascent
    (Pair.finiteAlgebra.isFiniteEtale_algebraHom (padicComplexPair p) ℂ_[p]) ?_ P P ?_
  · have h := isPseudoUniformizer_natCast_padicComplex p
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span h.isTopologicallyNilpotent) h.isUnit
  · exact (LocalPerfectoid.IntegralChoice.uniform_iff P
      (padicComplexPair p).isRingOfIntegralElements).mpr
        ((isStablyUniform_iff_forall_isUniform_completionLocObj P).mp this)

example (P Q : PairOfDefinition ℂ_[p]) :
    LocalPerfectoid.IntegralChoice.RationalSectionsUniform P (padicComplexPair p).plus :=
  ScottishNine.problem9_huber_descent
    (Pair.finiteAlgebra.isFiniteEtale_algebraHom (padicComplexPair p) ℂ_[p]) inferInstance P Q
      (rationalSectionsUniform_padicComplex p Q)

/-! ## Question 16: for some actions the quotient sheaf is a diamond

The challenge file states that for other actions it is not. -/

open ScottishSixteen ScottishSixteen.Support CategoryTheory Limits in
example : ∃ (X : Sheaf (Perf.Space.topology (Perf.vTopology p)) (Type 1))
    (ρ : Multiplicative (ZMod 2) →* End X), Perf.Space.Diamond (colimit (SingleObj.functor ρ)) := by
  have h : SupportIdeal (Set.univ : Sys) := ⟨fun _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, k, _⟩ := Perf.Space.actual_action p Set.univ h
  exact ⟨_, _, k.mpr ⟨Set.univ, trivial, fun S _ ↦ by simp⟩⟩

/-! ## Question 18: the trace test holds for `ℂ_[p]` and fails for `ℚ_[p]` -/

theorem traceCriterion_padicComplex :
    ScottishEighteen.TraceCriterion p (fun _ : ℕ ↦ ℂ_[p]) fun _ _ _ ↦ RingHom.id _ :=
  (ScottishEighteen.perfectoid_iff_spectral p (fun _ ↦ ℂ_[p]) (fun _ _ _ ↦ RingHom.id _)
    (fun _ x n _ ↦ norm_pow x n) (RingHom.id ℂ_[p]) (fun _ ↦ RingHom.id _) (fun _ ↦ isometry_id)
    (fun _ _ _ _ ↦ rfl) (dense_univ.mono fun x _ ↦ Set.mem_iUnion.mpr ⟨0, x, rfl⟩)).mp
      inferInstance

theorem not_traceCriterion_padic :
    ¬ ScottishEighteen.TraceCriterion p (fun _ : ℕ ↦ ℚ_[p]) fun _ _ _ ↦ RingHom.id _ :=
  fun h ↦ not_isPerfectoidTateRing_padic p <|
  (ScottishEighteen.perfectoid_iff_spectral p (fun _ ↦ ℚ_[p]) (fun _ _ _ ↦ RingHom.id _)
    (fun _ x n _ ↦ norm_pow x n) (RingHom.id ℚ_[p]) (fun _ ↦ RingHom.id _) (fun _ ↦ isometry_id)
    (fun _ _ _ _ ↦ rfl) (dense_univ.mono fun x _ ↦ Set.mem_iUnion.mpr ⟨0, x, rfl⟩)).mpr h

instance : DirectedSystem (fun _ : ℕ ↦ ℂ_[p]) fun _ _ _ ↦ ⇑(RingHom.id ℂ_[p]) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩

/-- The version for sequences of Huber pairs, without uniformity. -/
example {π : ℂ_[p]} (hπ : IsPseudoUniformizer π) :=
  (ScottishEighteen.perfectoid_iff_original (fun _ : ℕ ↦ padicComplexPair p)
    (fun _ _ _ ↦ RingHom.id ℂ_[p]) (fun _ _ _ ↦ continuous_id) (fun _ _ _ _ h ↦ h) hπ p).mpr
      (traceCriterion_padicComplex p)

/-! The frame theorem applies to the constant local system of rank one. -/

section Frames

open CategoryTheory Limits Opposite AlgebraicGeometry ScottishEighteen PairSite FibreSite

variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of A)) [ConnectedSpace (Spec (.of A))]

instance : HasSheafify (site x) AddCommGrpCat.{0} := hasSheafifyEssentiallySmallSite _ _

/-- The fibre of a constant sheaf. -/
def fibreConstantSheafIso (M : AddCommGrpCat.{0}) :
    Fibre (geometricFibre x) ((constantSheaf (site x) AddCommGrpCat.{0}).obj M) ≅ M :=
  let Φ := point (geometricFibre x)
  have : IsIso (Φ.presheafFiber.map (toSheafify (site x) ((Functor.const _).obj M))) :=
    Φ.W_isInvertedBy_presheafFiber _ (GrothendieckTopology.W_toSheafify _ _)
  have : IsCofiltered Φ.fiber.Elements := Φ.isCofiltered
  have : IsConnected Φ.fiber.Elementsᵒᵖ := IsFiltered.isConnected _
  (asIso (Φ.presheafFiber.map (toSheafify (site x) ((Functor.const _).obj M)))).symm ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso (isColimitConstCocone Φ.fiber.Elementsᵒᵖ M)

/-- Reduction from `ℤ / p ^ (n + 2)` to `ℤ / p ^ (n + 1)`. -/
def reduce (n : ℕ) :
    AddCommGrpCat.of (Frames.Vectors p 1 (n + 1)) ⟶ .of (Frames.Vectors p 1 n) :=
  AddCommGrpCat.ofHom ((ZMod.castHom (pow_dvd_pow p (Nat.le_succ (n + 1)))
    (ZMod (p ^ (n + 1)))).toAddMonoidHom.compLeft (Fin 1))

instance (n : ℕ) : Epi (reduce p n) := (AddCommGrpCat.epi_iff_surjective _).mpr fun v ↦
  have h := ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_succ (n + 1)))
  ⟨fun i ↦ (h (v i)).choose, funext fun i ↦ (h (v i)).choose_spec⟩

instance (n : ℕ) : Epi ((constantSheaf (site x) AddCommGrpCat.{0}).map (reduce p n)) := by
  have := (constantSheafAdj (site x) AddCommGrpCat.{0} terminalIsTerminal).isLeftAdjoint
  infer_instance

example := frame_tower (p := p) (d := 1) (A := ℂ_[p]) (𝟙 (Spec (.of ℂ_[p])))
  (fun n ↦ (constantSheaf _ _).obj (.of (Frames.Vectors p 1 n)))
  (fun n ↦ (constantSheaf _ _).map (reduce p n))
  (fun n ↦ ⟨(fibreConstantSheafIso (𝟙 (Spec (.of ℂ_[p])))
    (.of (Frames.Vectors p 1 n))).addCommGroupIsoToAddEquiv.symm⟩)

end Frames

/-! ## Question 20: Swan seminormality holds for fields and fails for the dual numbers -/

theorem swanSeminormal_field (K : Type) [Field K] : ScottishTwenty.SwanSeminormal K := by
  intro x y h
  rcases eq_or_ne x 0 with rfl | hx
  · refine ⟨0, by simp, ?_⟩
    have : y ^ 2 = 0 := by rw [← h]; simp
    simpa using (pow_eq_zero_iff two_ne_zero).mp this |>.symm
  · refine ⟨y / x, ?_, ?_⟩
    · rw [div_pow, ← h]; field_simp
    · rw [div_pow, div_eq_iff (pow_ne_zero 3 hx), h]; ring

theorem not_swanSeminormal_dualNumber : ¬ ScottishTwenty.SwanSeminormal (DualNumber ℚ) := by
  intro h
  have : IsReduced (DualNumber ℚ) := ScottishTwenty.reduced_of_swan h
  have h0 : (DualNumber.eps : DualNumber ℚ) = 0 := IsNilpotent.eq_zero ⟨2, by simp [pow_two]⟩
  simpa using congrArg TrivSqZeroExt.snd h0

example (w : powerBoundedSubring ℂ_[p]) (hw : IsPseudoUniformizer (w : ℂ_[p])) :
    ScottishTwenty.PerfectoidCompletion ℂ_[p] w p hw :=
  LocalPerfectoid.ScottishBook.problem20 p ℂ_[p] ℂ_[p] (swanSeminormal_field _) w hw

theorem swanSeminormal_integers :
    ScottishTwenty.SwanSeminormal (powerBoundedSubring ℂ_[p]) := by
  intro x y h
  obtain ⟨z, hz, hz'⟩ := swanSeminormal_field ℂ_[p] x y (congrArg Subtype.val h)
  have hb : z ∈ powerBoundedSubring ℂ_[p] :=
    mem_powerBoundedSubring.mpr (.of_pow two_ne_zero (hz ▸ mem_powerBoundedSubring.mp x.2))
  exact ⟨⟨z, hb⟩, Subtype.ext hz, Subtype.ext hz'⟩

/-- The version over an integral perfectoid ring. -/
example : IsIntegralPerfectoid p (AdicCompletion
    (Ideal.span {(p : powerBoundedSubring ℂ_[p])}) (powerBoundedSubring ℂ_[p])) :=
  LocalPerfectoid.ScottishBook.problem20_integral p (powerBoundedSubring ℂ_[p]) _
    (swanSeminormal_integers p)

/-! ## Question 21: a perfectoid ring has perfectoid neighbourhoods -/

example : ¬ ScottishBook.Question21.NoPerfectoidNeighbourhood ℂ_[p] := by
  rintro ⟨x, hx⟩
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := ℂ_[p])
  have hP : P.ringOfDefinition ≤ (padicComplexPair p).plus := by
    rw [padicComplexPair, Pair.powerBounded_plus]
    exact P.le_powerBoundedSubring
  have := ScottishTwentySix.isIso_scalar (padicComplexPair p) hP ⊤
    ⟨⟨by simpa [padicComplexPair] using x, trivial⟩⟩
  have : CategoryTheory.IsIso (ScottishBook.Question39.toGlobal (padicComplexPair p) P) := by
    have h := CategoryTheory.Functor.map_isIso (TopCommRingCat.isCompleteSeparated.ι ⋙
      CategoryTheory.forget₂ TopCommRingCat CommRingCat)
        (toPresentationLimit (P := P) (padicComplexPair p).plus ⊤)
    exact CategoryTheory.IsIso.comp_isIso' (CategoryTheory.Functor.map_isIso _ _)
      (CategoryTheory.IsIso.comp_isIso' h inferInstance)
  exact hx P ⊤ trivial ℂ_[p] p ⟨(CategoryTheory.asIso
    (ScottishBook.Question39.toGlobal (padicComplexPair p) P)).commRingCatIsoToRingEquiv⟩

/-! ## Questions 22, 32, 33 and 36 -/

example := LocalPerfectoid.ScottishBook.problem22 p (RingHom.id ℂ_[p]) continuous_id

example := LocalPerfectoid.ScottishBook.problem22_integral_of_nontrivial p
  (RingHom.id (powerBoundedSubring ℂ_[p]))

example (n : ℕ) (J) :=
  LocalPerfectoid.ScottishBook.problem32_quotient ℂ_[p] ℂ_[p] continuous_id p n J

example (r : ℝ) [Fact (0 < r)] := LocalPerfectoid.ScottishBook.problem32_any_radius ℂ_[p] ℂ_[p]
  continuous_id p (fun _ : Fin 1 ↦ r)
  (AlgHom.id ℂ_[p] (MvPowerSeries.IsRestricted.subring (R := ℂ_[p]) fun _ : Fin 1 ↦ r))
  continuous_id fun x ↦ ⟨x, rfl⟩

example (x : F p) (hx : IsPseudoUniformizer x) := ScottishBook.Question33.sheafiness p (F p)
  (Pair.powerBounded (F p)) x hx.isTopologicallyNilpotent

example := (LocalPerfectoid.ScottishBook.problem36_criterion p (RingHom.id (F p))
  continuous_id).mp Function.bijective_id

/-! ## Question 25: the limit along the `p`-th power map is perfectoid, a constant tower is not -/

section Question25

open ScottishTwentyFive ScottishTwentyFive.Disc MvPowerSeries

theorem finite_and_flat_of_bijective {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι]
    (f : R →+* S) (e : ι → S) (h : Function.Bijective fun y : ι → R ↦ ∑ i, f (y i) * e i) :
    f.Finite ∧ f.Flat := by
  let := f.toAlgebra
  have hL : Function.Bijective (Fintype.linearCombination R e) := by
    convert h using 2 with y
    simp only [Fintype.linearCombination_apply, Algebra.smul_def]
    rfl
  let L := LinearEquiv.ofBijective _ hL
  exact ⟨Module.Finite.equiv L, Module.Flat.of_linearEquiv L.symm⟩

variable (I K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]

/-- The endomorphism of a closed polydisc raising every coordinate to the power `p`. -/
def powMap : Tate I K →ₐ[K] Tate I K where
  toFun f := ⟨expand p (Fact.out : p.Prime).ne_zero f.1, IsRestricted.mem_subring.mpr
    ((isRestricted_expand_iff p (Fact.out : p.Prime).ne_zero (fun _ ↦ one_pow p)).mpr
      (IsRestricted.mem_subring.mp f.2))⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' r := Subtype.ext ((expand p (Fact.out : p.Prime).ne_zero).commutes r)

theorem powMap_coe (f : Tate I K) :
    (powMap p I K f : MvPowerSeries I K) = expand p (Fact.out : p.Prime).ne_zero f.1 := rfl

theorem powMap_coord (b : I) :
    powMap p I K ((coord b : powerBoundedSubring (Tate I K)) : Tate I K) =
      ((coord b : powerBoundedSubring (Tate I K)) : Tate I K) ^ p := by
  rw [coord_coe]
  exact Subtype.ext (expand_X p _ b)

variable [Fintype I]

/-- The monomials with exponents less than `p` are a basis over the `p`-th power map. -/
theorem powMap_finite_and_flat : (powMap p I K).Finite ∧ (powMap p I K).toRingHom.Flat := by
  classical
  have hp := (Fact.out : p.Prime).ne_zero
  let e (ν : I → Fin p) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν)
  have hc (y : (I → Fin p) → Tate I K) (μ : I →₀ ℕ) (ν : I → Fin p) :
      coeff (p • μ + e ν) (∑ ν', powMap p I K (y ν') *
        ⟨monomial (e ν') 1, isRestricted_monomial _ _ _⟩ : Tate I K).1 = coeff μ (y ν).1 := by
    rw [← coeff_sum_monomial_mul_expand p hp (fun ν ↦ (y ν).1) μ ν]
    congr 1
    simp [mul_comm, powMap_coe, e]
  refine finite_and_flat_of_bijective (powMap p I K).toRingHom
    (fun ν ↦ ⟨monomial (e ν) 1, isRestricted_monomial _ _ _⟩) ⟨fun y z h ↦ ?_, fun x ↦ ?_⟩
  · funext ν
    refine Subtype.ext (MvPowerSeries.ext fun μ ↦ ?_)
    rw [← hc y μ ν, ← hc z μ ν]
    exact congrArg (fun w : Tate I K ↦ coeff (p • μ + e ν) w.1) h
  · refine ⟨fun ν ↦ ⟨fun μ ↦ coeff (p • μ + e ν) x.1, IsRestricted.coeff_nsmul_add x.2 hp
      (by simp) (e ν)⟩, Subtype.ext (MvPowerSeries.ext fun α ↦ ?_)⟩
    have hα : α = p • Finsupp.equivFunOnFinite.symm (fun i ↦ α i / p) +
        e fun i ↦ ⟨α i % p, Nat.mod_lt _ (Nat.pos_of_ne_zero hp)⟩ := by
      ext i
      simp [e, Nat.div_add_mod]
    conv_lhs => rw [hα]
    refine (hc _ _ _).trans ?_
    conv_rhs => rw [hα]
    rfl

variable [CompleteSpace K]

local instance : IsTateRing (Tate I K) := IsTateRing.of_normedAlgebra K _

theorem onIntegral_powMap_coord (hf : (powMap p I K).Finite)
    (hl : (powMap p I K).toRingHom.Flat) (b : I) :
    onIntegral (powMap p I K) hf hl (coord b) = coord b ^ p := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  exact powMap_coord p I K b

variable [IsPerfectoidField p K]

theorem affinoidLimit_powMap_aux (hf : (powMap p I K).Finite)
    (hl : (powMap p I K).toRingHom.Flat) : AffinoidLimit (powMap p I K).toRingHom p := by
  let : CharP 𝓀[K] p := residue_char p
  refine (problem25_affinoid (powMap p I K) hf hl p).mpr fun a i ↦ ?_
  have h1 (b : I) :
      specialFibre (powMap p I K) hf hl (MvPolynomial.X b) = MvPolynomial.X b ^ p := by
    rw [specialFibre_coord, onIntegral_powMap_coord, map_pow, red_coord]
  have h2 (n : ℕ) : ((specialFibre (powMap p I K) hf hl).toRingHom ^ n) (MvPolynomial.X a) =
      MvPolynomial.X a ^ p ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, map_pow]
      exact (congrArg (· ^ p ^ n) (h1 a)).trans (by rw [← pow_mul, pow_succ'])
  have : Nonempty I := ⟨a⟩
  rw [h2, MvPolynomial.pderiv_pow, Nat.cast_pow, CharP.cast_eq_zero,
    zero_pow Fintype.card_ne_zero, zero_mul, zero_mul]

/-- The limit of a closed polydisc along the `p`-th power map is perfectoid. -/
theorem affinoidLimit_powMap : AffinoidLimit (powMap p I K).toRingHom p :=
  affinoidLimit_powMap_aux p I K (powMap_finite_and_flat p I K).1 (powMap_finite_and_flat p I K).2

theorem not_affinoidLimit_id_aux (hf : (AlgHom.id K (Tate Unit K)).Finite)
    (hl : (AlgHom.id K (Tate Unit K)).toRingHom.Flat) :
    ¬ AffinoidLimit (AlgHom.id K (Tate Unit K)).toRingHom p := by
  intro h
  have hd := (problem25_affinoid _ hf hl p).mp h () ()
  rw [Fintype.card_unit, pow_one] at hd
  change MvPolynomial.pderiv () (specialFibre _ hf hl (MvPolynomial.X ())) = 0 at hd
  rw [specialFibre_coord, show onIntegral _ hf hl (coord ()) = coord () from Subtype.ext rfl,
    red_coord, MvPolynomial.pderiv_X_self] at hd
  exact one_ne_zero hd

/-- The constant tower of the closed disc does not have a perfectoid limit. -/
theorem not_affinoidLimit_id : ¬ AffinoidLimit (AlgHom.id K (Tate Unit K)).toRingHom p :=
  not_affinoidLimit_id_aux p K (AlgHom.Finite.id _ _) (RingHom.Flat.id _)

/-- The criterion for strict affinoids gives both answers on the closed disc. -/
example (hA : IsAffinoidAlgebra K (Tate Unit K)) :
    (∀ a, ∃ (n : ℕ) (b : _), ((powMap p Unit K).reductionMap hA hA ^ n) a = b ^ p) ∧
      ¬ ∀ a, ∃ (n : ℕ) (b : _), ((AlgHom.id K (Tate Unit K)).reductionMap hA hA ^ n) a = b ^ p :=
  ⟨(ScottishBook.Question25.affinoid p hA _ (powMap_finite_and_flat p Unit K).1).1.mp
    (affinoidLimit_powMap p Unit K), fun h ↦ not_affinoidLimit_id p K
      ((ScottishBook.Question25.affinoid p hA _ (AlgHom.Finite.id _ _)).1.mpr h)⟩

/-- The adic spectrum of `ℂ_[p]`. -/
def spaPadicComplex (P : PairOfDefinition ℂ_[p])
    (hP : P.ringOfDefinition ≤ (padicComplexPair p).plus) : AdicSpace.{0} :=
  ⟨presentationLimitPreAdicSpace P (padicComplexPair p).plus
    (padicComplexPair p).isRingOfIntegralElements.isPowerBounded_of_mem hP, by
      have := isStablyUniform_padicComplex p
      exact isAdic_presentationLimitPreAdicSpace P _ _ hP
        ((isSheafyForEveryPresentation_of_isStablyUniform
          (padicComplexPair p).isRingOfIntegralElements).isSheaf P hP)⟩

theorem isLocallyNoetherianAnalytic_spaPadicComplex (P : PairOfDefinition ℂ_[p])
    (hP : P.ringOfDefinition ≤ (padicComplexPair p).plus) :
    (spaPadicComplex p P hP).IsLocallyNoetherianAnalytic :=
  fun _ ↦ ⟨⊤, ⟨ℂ_[p], _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, padicComplexPair p, P, hP, ⟨PreAdicSpace.restrictTopIso _⟩⟩,
      trivial⟩

/-- The test on finite stages applies to self-maps of this space. -/
example (P : PairOfDefinition ℂ_[p]) (hP : P.ringOfDefinition ≤ (padicComplexPair p).plus) :=
  Eventual.Rigid.problem25_rational p (𝟙 (spaPadicComplex p P hP))
    (isLocallyNoetherianAnalytic_spaPadicComplex p P hP)
    (CategoryTheory.MorphismProperty.id_mem _ _)

end Question25

/-! ## Question 26: there are modules of the kind considered on every space -/

example (X : AdicSpace.{0}) :
    (SheafOfModules.free (R := ScottishTwentySix.analyticRing X) PUnit).IsQuasicoherent :=
  inferInstance

/-! ## Questions 34 and 40: the conditions on fibres range over a nonempty space -/

example {R : Type} [NormedCommRing R] [IsDomain R] [IsTateRing R] [IsUltrametricDist R] :
    (spa (Pair.powerBounded R).plus).Nonempty :=
  Set.ne_empty_iff_nonempty.mp fun h ↦ not_subsingleton R
    ((spa_eq_empty_iff_subsingleton _ (Pair.powerBounded R).isRingOfIntegralElements).mp h)

/-! ## Question 35: the conditions on a replacement are satisfied by the identity -/

example {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
    (P : Pair A) : Function.Bijective (Pair.Hom.id P).spaComap ∧
      LocalPerfectoid.ScottishBook.Obstruction.ResidueIsos (Pair.Hom.id P) := by
  refine ⟨by rw [Pair.Hom.spaComap_id]; exact Function.bijective_id, fun y ↦ ?_⟩
  have key (z : spa P.plus) (h : z = y) : ∃ e : (residueFieldValuation z.val).Completion ≃+*
      (residueFieldValuation y.val).Completion, Continuous e ∧ Continuous e.symm ∧
        ∀ a, e (residueFieldCompletionMap z.val a) = residueFieldCompletionMap y.val a := by
    subst h
    exact ⟨RingEquiv.refl _, continuous_id, continuous_id, fun _ ↦ rfl⟩
  obtain ⟨e, h, h', he⟩ := key _ (congrFun (Pair.Hom.spaComap_id P) y)
  exact ⟨e, h, h', fun a ↦ (he a).trans (by rw [Pair.Hom.toRingHom_id]; rfl)⟩

/-! ## Question 37: the derivative test and the rank bound at the origin of the disc over `ℚ_[p]` -/

section Question37

open ScottishThirtySeven.Horizontal

instance : IsStronglyNoetherian ℚ_[p] := isAffinoidAlgebra_self.isStronglyNoetherian

/-- The ideal of restricted series in one variable which vanish at the origin. -/
def origin : Ideal (Multi ℚ_[p] 1) :=
  RingHom.ker (MvPowerSeries.constantCoeff.comp (Subring.subtype _))

instance : (origin p).IsPrime := RingHom.ker_isPrime _

theorem mem_origin {f : Multi ℚ_[p] 1} :
    f ∈ origin p ↔ MvPowerSeries.constantCoeff f.val = 0 := Iff.rfl

theorem mk_origin (f : Multi ℚ_[p] 1) : Ideal.Quotient.mk (origin p) f =
    algebraMap ℚ_[p] (Multi ℚ_[p] 1 ⧸ origin p) (MvPowerSeries.constantCoeff f.val) := by
  rw [IsScalarTower.algebraMap_apply ℚ_[p] (Multi ℚ_[p] 1), Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq, mem_origin, algebraMap_weightedRestrictedSubring]
  simp [coe_weightedC]

instance : CharZero (Multi ℚ_[p] 1 ⧸ origin p) :=
  charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective

theorem weightedX_mem_origin : weightedX _ isWeightFamily_one_weight 0 ∈ origin p := by
  simp [mem_origin]

theorem origin_not_extended :
    let c : ℚ_[p] →+* Series ℚ_[p] := weightedC _ isWeightFamily_one_weight
    ((origin p).comap c).map c ≠ origin p := by
  intro c h
  have hc : (origin p).comap c = ⊥ := by
    refine (Ideal.eq_bot_or_top _).resolve_right fun h' ↦ ?_
    exact (inferInstance : ((origin p).comap c).IsPrime).ne_top h'
  rw [hc, Ideal.map_bot] at h
  have := h ▸ weightedX_mem_origin p
  simpa using congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) 1) ∘ Subtype.val)
    ((Submodule.mem_bot _).mp this)

example : ∃ f ∈ origin p, D f ∉ origin p :=
  exists_derivative (origin p) (fun n hn h ↦ hn.ne' (by simpa [mem_origin] using h))
    (origin_not_extended p)

example : 1 ≤ jacRank (origin p) (partialD (A := ℚ_[p])) := by
  have hs : Function.Surjective (algebraMap ℚ_[p] (Multi ℚ_[p] 1 ⧸ origin p)) := fun x ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨_, (mk_origin p f).symm⟩
  let C := (Algebra.adjoin ℚ_[p] (Set.range (Fin.elim0 : Fin 0 → Multi ℚ_[p] 1))).topologicalClosure
  have : Module.Finite C ((Multi ℚ_[p] 1 ⧸ origin p) ⧸
      (⊥ : Ideal ℚ_[p]).map (algebraMap ℚ_[p] (Multi ℚ_[p] 1 ⧸ origin p))) := by
    refine Module.Finite.of_surjective (Algebra.linearMap C _) fun x ↦ ?_
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨a, rfl⟩ := hs y
    exact ⟨algebraMap ℚ_[p] C a, rfl⟩
  simpa using restricted_rank_bound_at (origin p) (Fin.elim0 : Fin 0 → Multi ℚ_[p] 1) ⊥
    (by rw [Ideal.map_bot]; exact bot_ne_top)

end Question37

/-! ## Question 39: integral cohomology is bounded for a point, not for the ring of Question 27 -/

section Question39

open ScottishBook.Question39 CategoryTheory TopologicalSpace ScottishThirtyNine.Charts

example (j : ℕ) (P : PairOfDefinition (ScottishTwentyFive.Disc.Tate Unit ℂ_[p])) :=
  ring_criterion (K := ℂ_[p]) isAffinoidAlgebra_tate
    (Pair.powerBounded (ScottishTwentyFive.Disc.Tate Unit ℂ_[p])) P
    (by rw [Pair.powerBounded_plus]; exact P.le_powerBoundedSubring) j

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

omit [CompleteSpace K] in
instance : Subsingleton (spa (Pair.powerBounded K).plus) := ⟨fun z w ↦ by
  apply Subtype.ext
  ext a b
  exact (vle_iff_norm_le_of_mem_spa z.property a b).trans
    (vle_iff_norm_le_of_mem_spa w.property a b).symm⟩

theorem killedThrough_field (P : PairOfDefinition K)
    (hP : P.ringOfDefinition ≤ (Pair.powerBounded K).plus) (j : ℕ) :
    KilledThrough (Pair.powerBounded K) P hP j := by
  have hs := Intrinsic.sheafy (K := K) (B := K) isAffinoidAlgebra_self (Pair.powerBounded K) P hP
  refine (killed_iff (Pair.powerBounded K) P hP hs j).mpr fun k ↦ ?_
  obtain ⟨u, hu⟩ := IsTateRing.exists_isPseudoUniformizer (A := K)
  refine ⟨⟨u, mem_powerBoundedSubring.mpr
    (.of_isTopologicallyNilpotent hu.isTopologicallyNilpotent)⟩, hu, fun z ↦ ?_⟩
  have := ScottishTwentySix.acyclic (X := TopCat.of (spa (Pair.powerBounded K).plus))
    (Integral.plusSheaf (Pair.powerBounded K).isRingOfIntegralElements.isPowerBounded_of_mem hP hs)
    (fun U V i hU ↦ by
      obtain ⟨x, hx⟩ := hU
      have e : U = V := le_antisymm i.le fun y _ ↦ Subsingleton.elim x y ▸ hx
      subst e
      rw [Subsingleton.elim i (𝟙 _)]
      infer_instance) k.val
  exact Subsingleton.elim _ _

theorem not_killedThrough_of_unbounded {A : Type} [NormedCommRing A] [IsUltrametricDist A]
    [CompleteSpace A] [IsTateRing A] (P : PairOfDefinition A)
    (hP : P.ringOfDefinition ≤ (Pair.powerBounded A).plus)
    (h : ScottishBook.Question27.Unbounded P) : ¬ KilledThrough (Pair.powerBounded A) P hP 1 := by
  rintro ⟨hs, hk⟩
  obtain ⟨u, hu, φ, hφ, hz⟩ := hk 0
  obtain ⟨hs', h⟩ := h
  obtain ⟨ψ, hψ, ⟨z, hne⟩, -⟩ := h u hu.isUnit
  have e : ψ = φ := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    apply funext
    rintro ⟨U⟩
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    exact Integral.incl_inj (Pair.powerBounded A).isRingOfIntegralElements.isPowerBounded_of_mem
      hP U ((hψ U z).trans (hφ U z).symm)
  exact hne (e ▸ hz z)

end Question39

/-! ## Question 40: the sufficient conditions hold for constant towers -/

example := ScottishForty.Monomial.perfectoid_of_supported p (RingHom.id ℂ_[p]) continuous_id
  (dense_univ.mono fun x _ ↦ ⟨1, fun _ ↦ x, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ .one, fun _ ↦ by
    simpa using mem_powerBoundedSubring.mp x.property, by simp⟩)

instance : DirectedSystem (fun _ : ℕ ↦ ↥(padicComplexPair p).plus)
    fun _ _ _ ↦ ⇑(RingHom.id ↥(padicComplexPair p).plus) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩

example := ScottishForty.GoodReduction.smooth_limit p (padicComplexPair p).plus
  (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  (fun _ ↦ (padicComplexPair p).plus) (fun _ _ _ ↦ RingHom.id _) (fun _ _ _ _ ↦ rfl)
  (fun i x ↦ ⟨i, le_rfl, Subalgebra.algebraMap_mem _ x⟩) (fun _ ↦ inferInstance)
  (fun _ ↦ RingHom.FaithfullyFlat.of_bijective Function.bijective_id)

theorem nodalCharts_self (R : Type) [CommRing R] : ScottishForty.NodalCharts R R :=
  ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fun m hm ↦
    ⟨1, fun h ↦ hm.ne_top ((Ideal.eq_top_iff_one m).mpr h), .inl inferInstance⟩⟩

example := ScottishForty.GoodReduction.nodal_limit p (padicComplexPair p).plus
  (fun _ ↦ (padicComplexPair p).plus)
  (fun _ ↦ mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  (fun _ ↦ nodalCharts_self _) (fun _ _ _ ↦ RingHom.id _) (fun _ _ _ _ ↦ rfl)
  (fun i x ↦ ⟨i, le_rfl, Subalgebra.algebraMap_mem _ x⟩)

/-- The split node `xy = p` over the integers of `ℂ_[p]`. -/
example := ScottishForty.Node.tower_of_parameter (padicComplexPair p).isRingOfIntegralElements p
  (IsUnit.mk0 _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  (p : (padicComplexPair p).plus)
  (IsUnit.mk0 _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

end NonVacuity
