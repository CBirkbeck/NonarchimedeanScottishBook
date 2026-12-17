module

public import LocalPerfectoid.Questions.Q18.Refinement
public import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.Pi
public import TauCeti.RingTheory.Etale.Torsor.Splitting
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.OpenMap

/-! # Domination by single-orbit finite étale charts -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Patch.Chart

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.AdicSpace
open CategoryTheory TopologicalSpace _root_.Algebra.TensorProduct
open scoped TensorProduct

theorem algebraic_lift {A B P : Type} [CommRing A] [CommRing B] [CommRing P]
    [Algebra A B] [Algebra A P] [Module.FaithfullyFlat A P]
    (hs : TauCeti.Algebra.IsTotallySplit P (P ⊗[A] B)) (y : Spv B) :
    ∃ (e : P), IsIdempotentElem e ∧ ∃ (σ : B →ₐ[A] P ⧸ Ideal.span {1 - e})
      (w : Spv (P ⧸ Ideal.span {1 - e})), comap σ.toRingHom w = y := by
  obtain ⟨m, e, he, ⟨a⟩⟩ := TauCeti.Algebra.isTotallySplit_iff.mp hs
  let c := _root_.Algebra.TensorProduct.comm A B P
  let i : B →ₐ[A] P ⊗[A] B := includeRight
  have hi : i.toRingHom = c.toRingHom.comp (algebraMap B (B ⊗[A] P)) := by
    ext b
    simp [i, c]
  have surj : Function.Surjective
      (PrimeSpectrum.comap (a.toRingEquiv.toRingHom.comp i.toRingHom)) := by
    rw [hi, PrimeSpectrum.comap_comp, PrimeSpectrum.comap_comp]
    exact (PrimeSpectrum.comap_surjective_of_faithfullyFlat.comp
      (PrimeSpectrum.comapEquiv c.toRingEquiv).symm.surjective).comp
        (PrimeSpectrum.comapEquiv a.toRingEquiv).symm.surjective
  obtain ⟨v, rfl⟩ := (comap_surjective_iff _).mpr surj y
  obtain ⟨j, w, rfl⟩ := exists_comap_evalRingHom_eq v
  refine ⟨e j, he j, (Pi.evalAlgHom A _ j).comp ((a.restrictScalars A).toAlgHom.comp i), w, ?_⟩
  rw [comap_comap]
  exact congrArg (comap · w) (RingHom.ext fun _ ↦ by simp)

variable {A B P : Chart}

theorem component [IsStablyUniform P.R] {x : Hom A B} {s : Hom A P}
    (hx : x.IsFiniteEtale) (hs : s.IsFiniteEtale)
    (e : P.R) (he : IsIdempotentElem e)
    (σ : B.R →+* P.R ⧸ Ideal.span {1 - e})
    (hσ : σ.comp x.toRingHom = (Ideal.Quotient.mk _).comp s.toRingHom)
    (w : Spv (P.R ⧸ Ideal.span {1 - e})) {b : B.X} (hw : comap σ w = (B.point b).val) :
    ∃ (W : Chart) (u : Hom P W) (v : Hom B W) (w₀ : W.X),
      PreAdicSpace.IsOpenImmersion (map u) ∧ u.comp s = v.comp x ∧ (map v).base w₀ = b := by
  let J : Ideal P.R := Ideal.span {1 - e}
  let q := Ideal.Quotient.mk J
  have hw' : comap q w ∈ spa P.pair.plus := by
    have hb : comap σ w ∈ spa B.pair.plus := hw.symm ▸ (B.point b).property
    let _ := x.toRingHom.toAlgebra
    let _ := s.toRingHom.toAlgebra
    have : Module.Finite A.R B.R := hx.finite
    have : Module.Finite A.R P.R := hs.finite
    have : IsModuleTopology A.R B.R := hx.isModuleTopology
    have : IsModuleTopology A.R P.R := hs.isModuleTopology
    have hb' : B.pair.plus =
      (integralClosure (A.pair.plus.map (algebraMap A.R B.R)) B.R).toSubring :=
      hx.plus_eq
    have hp' : P.pair.plus =
      (integralClosure (A.pair.plus.map (algebraMap A.R P.R)) P.R).toSubring :=
      hs.plus_eq
    rw [hb', mem_spa_integralClosure_iff, comap_comap] at hb
    rw [hp', mem_spa_integralClosure_iff, comap_comap]
    change comap (σ.comp x.toRingHom) w ∈ _ at hb
    rw [hσ] at hb
    exact hb
  let p : P.Val := ⟨comap q w, hw'⟩
  let U : Set P.X := P.point ⁻¹' (Subtype.val ⁻¹' (suppFun ⁻¹' (PrimeSpectrum.basicOpen e : Set _)))
  have hp : P.point.symm p ∈ U := by
    unfold U
    rw [Set.mem_preimage, Homeomorph.apply_symm_apply]
    rw [Set.mem_preimage, Set.mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
      suppFun_asIdeal]
    change e ∉ (comap q w).supp
    rw [supp_comap, Ideal.mem_comap]
    have hq : q e = 1 := by
      have hz : q (1 - e) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      rwa [map_sub, map_one, sub_eq_zero, eq_comm] at hz
    rw [hq]
    exact w.supp.one_notMem
  have ho : IsOpen U := (((PrimeSpectrum.basicOpen e).isOpen.preimage continuous_suppFun).preimage
    continuous_subtypeVal).preimage P.point.continuous
  obtain ⟨W, u, V, -, hu, -, h₁, h₂⟩ := choose_rational (A := P) hp ho
  have hunit : IsUnit (u.toRingHom e) := by
    apply (isUnit_iff_forall_mem_spa_notMem_supp W.pair.plus W.pair.isRingOfIntegralElements _).mpr
    intro z hz
    obtain ⟨a, ha⟩ := W.point.surjective ⟨z, hz⟩
    have hh : e ∉ (P.point ((map u).base a)).val.supp := by
      rw [← suppFun_asIdeal, ← PrimeSpectrum.mem_basicOpen]
      exact h₂ ⟨a, rfl⟩
    rw [point_map, ha, Pair.Hom.spaComap_val, supp_comap, Ideal.mem_comap] at hh
    exact hh
  have he' : u.toRingHom (1 - e) = 0 := by
    apply hunit.mul_right_cancel
    rw [← map_mul, zero_mul, sub_mul, one_mul, he.eq, sub_self, map_zero]
  let l := Ideal.Quotient.lift J u.toRingHom
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr he')))
  have hl : l.comp q = u.toRingHom := Ideal.Quotient.lift_comp_mk _ _ _
  obtain ⟨v, hv⟩ := hx.exists_hom (u.comp s) (l.comp σ) (by
    rw [RingHom.comp_assoc, hσ, ← RingHom.comp_assoc, hl, Pair.Hom.toRingHom_comp])
  obtain ⟨w₀, hw₀⟩ := h₁
  have hl' : comap l (W.point w₀).val = w := by
    apply comap_injective (show Function.Surjective q from Ideal.Quotient.mk_surjective)
    rw [comap_comap, hl, ← Pair.Hom.spaComap_val, ← point_map, hw₀, Homeomorph.apply_symm_apply]
  refine ⟨W, u, v, w₀, hu.immersion, Pair.Hom.ext ?_, B.point.injective (Subtype.ext ?_)⟩
  · rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp, hv, RingHom.comp_assoc, hσ,
      ← RingHom.comp_assoc, hl]
  · rw [point_map, Pair.Hom.spaComap_val, hv, ← comap_comap, hl', hw]

/-- Every two points over the same point are related by a self-map over the base. -/
def SingleOrbit (s : Hom A P) : Prop :=
  ∀ p q : P.X, (map s).base p = (map s).base q →
    ∃ f : P.XSpace ⟶ P.XSpace, f ≫ morphism s = morphism s ∧ f.hom.base p = q

theorem singleOrbit {G : Type} [Group G] [Finite G] [Algebra A.R P.R]
    [MulSemiringAction G P.R] [SMulCommClass G A.R P.R]
    [TauCeti.Algebra.IsFiniteEtaleTorsor G A.R P.R]
    [IsModuleTopology A.R P.R] {s : Hom A P} (hs : s.IsFiniteEtale)
    (h : s.toRingHom = algebraMap A.R P.R) : SingleOrbit s := by
  have hp : P.pair.plus = (integralClosure (A.pair.plus.map (algebraMap A.R P.R)) P.R).toSubring :=
    h ▸ hs.plus_eq
  obtain ⟨-, -, ho⟩ := Pair.Hom.spaComap_orbits_of_isFiniteEtaleTorsor (G := G) h hp
  intro p q he
  obtain ⟨g, hg⟩ := (ho (P.point p) (P.point q)).mp (by rw [← point_map, ← point_map, he])
  let φ := MulSemiringAction.toAlgHom A.R P.R g⁻¹
  have eq : φ.toRingHom.comp s.toRingHom = s.toRingHom := by rw [h]; exact φ.comp_algebraMap
  obtain ⟨j, hj⟩ := hs.exists_hom s φ.toRingHom eq
  have hjs : j.comp s = s := Pair.Hom.ext (by rw [Pair.Hom.toRingHom_comp, hj, eq])
  refine ⟨morphism j, InducedCategory.hom_ext (show map j ≫ map s = map s by rw [← map_comp, hjs]),
    P.point.injective (Subtype.ext ?_)⟩
  change (P.point ((map j).base p)).val = (P.point q).val
  rw [point_map, Pair.Hom.spaComap_val, hj, hg, smul_def]
  rfl

theorem open_finite {x : Hom A B} (hx : x.IsFiniteEtale) : IsOpenMap (map x).base := by
  have eq : ⇑(map x).base = A.point.symm ∘ x.spaComap ∘ B.point := by
    funext p
    simp only [Function.comp_apply, ← point_map, Homeomorph.symm_apply_apply]
  rw [eq]
  exact A.point.symm.isOpenMap.comp (hx.isOpenMap_spaComap.comp B.point.isOpenMap)

/-- A finite étale chart is dominated around any chosen point by an open
in a single-orbit finite étale chart. Neither the base nor the given finite
étale chart needs to be connected or of constant rank. -/
theorem orbit_refinement [IsStablyUniform A.R] {x : Hom A B}
    (hx : x.IsFiniteEtale) (b : B.X) :
    ∃ (P : Chart) (s : Hom A P), s.IsFiniteEtale ∧ SingleOrbit s ∧
      ∃ (W : Chart) (u : Hom P W) (v : Hom B W) (w₀ : W.X),
      PreAdicSpace.IsOpenImmersion (map u) ∧ u.comp s = v.comp x ∧ (map v).base w₀ = b := by
  let _ := x.toRingHom.toAlgebra
  have : Module.Finite A.R B.R := hx.finite
  have : Algebra.Etale A.R B.R := hx.etale
  obtain ⟨G, _, _, T, _, _, _, _, hT, hsplit⟩ :=
    TauCeti.Algebra.exists_isFiniteEtaleTorsor_isTotallySplit A.R B.R
  have : Module.FaithfullyFlat A.R T := hT.faithfullyFlat
  have : Module.Finite A.R T := hT.finite
  have : Algebra.Etale A.R T := hT.etale
  let _ := moduleTopology A.R T
  have : IsModuleTopology A.R T := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing A.R T
  let _ := IsTopologicalAddGroup.rightUniformSpace T
  have : IsUniformAddGroup T := isUniformAddGroup_of_addCommGroup
  have : IsTateRing T := IsTateRing.of_isModuleTopology (A := A.R)
  have : Module.FinitePresentation A.R T :=
    Module.FinitePresentation.of_finite_of_finitePresentation A.R _
  have : Module.Projective A.R T := Module.Flat.projective_of_finitePresentation
  obtain ⟨_, _⟩ := (isNaturallyComplete_iff (A := A.R) (M := T)).mp
    IsNaturallyComplete.of_projective
  have : IsStablyUniform T := ScottishNine.stablyUniform_finite_etale_complete (A := A.R)
  let E := A.pair.finiteAlgebra T
  let P : Chart :=
    ⟨T, E, isSheafyForEveryPresentation_of_isStablyUniform E.isRingOfIntegralElements⟩
  let s : Hom A P := Pair.finiteAlgebra.algebraHom A.pair T
  have he : s.IsFiniteEtale := Pair.finiteAlgebra.isFiniteEtale_algebraHom A.pair T
  have hs : s.toRingHom = algebraMap A.R T := Pair.finiteAlgebra.algebraHom_toRingHom A.pair T
  refine ⟨P, s, he, singleOrbit (G := G) he hs, ?_⟩
  obtain ⟨e, he', σ, w, hw⟩ := algebraic_lift hsplit (B.point b).val
  refine component hx he e he' σ.toRingHom ?_ w hw
  change σ.toRingHom.comp (algebraMap A.R B.R) =
    (Ideal.Quotient.mk (Ideal.span {1 - e})).comp (s.toRingHom : A.R →+* T)
  rw [hs, show σ.toRingHom.comp (algebraMap A.R B.R) = _ from σ.comp_algebraMap,
    IsScalarTower.algebraMap_eq A.R T, Ideal.Quotient.algebraMap_eq]

end ScottishEighteen.Patch.Chart
end
