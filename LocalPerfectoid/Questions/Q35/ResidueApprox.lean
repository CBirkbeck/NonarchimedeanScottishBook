module
public import LocalPerfectoid.Questions.Q35.ConcreteObstructionRank
public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Completion

/-!
# Approximating elements by fractions via the completed residue extension

The map on the completed residue fields is required to commute with the
two structure maps. Even density of its image suffices for approximation.
-/
@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Obstruction
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology Filter
open scoped NNReal

variable {A B : Type*} [CommRing A] [CommRing B]

theorem fraction_rep (x : Spv A) (z : WithVal (residueFieldValuation x)) :
    ∃ a c : A, residueFieldCompletionMap x c ≠ 0 ∧
    residueFieldCompletionMap x a / residueFieldCompletionMap x c =
      (z : (residueFieldValuation x).Completion) := by
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective (A ⧸ x.supp)
    (WithVal.equiv (residueFieldValuation x) z)
  have hne := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (K := x.supp.ResidueField) hb
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
  have he : algebraMap A (WithVal (residueFieldValuation x)) a /
      algebraMap A (WithVal (residueFieldValuation x)) b = z := by
    apply (WithVal.equiv (residueFieldValuation x)).injective
    rw [map_div₀,WithVal.algebraMap_right_apply,WithVal.algebraMap_right_apply]
    rw [IsScalarTower.algebraMap_eq A (A ⧸ x.supp) x.supp.ResidueField]
    exact h
  refine ⟨a,b,?_,?_⟩
  · let j : WithVal (residueFieldValuation x) →+* (residueFieldValuation x).Completion :=
      UniformSpace.Completion.coeRingHom
    rw [residueFieldCompletionMap_apply]
    change j (algebraMap A (WithVal (residueFieldValuation x)) b) ≠ 0
    apply (map_ne_zero_iff j j.injective).mpr
    apply fun h' ↦ hne ?_
    have hm := congrArg (WithVal.equiv (residueFieldValuation x)) h'
    rw [map_zero, WithVal.algebraMap_right_apply,
      IsScalarTower.algebraMap_eq A (A ⧸ x.supp) x.supp.ResidueField] at hm
    exact hm
  · rw [← he,residueFieldCompletionMap_apply,residueFieldCompletionMap_apply]
    exact (map_div₀ (UniformSpace.Completion.coeRingHom : WithVal (residueFieldValuation x) →+* (residueFieldValuation x).Completion) (algebraMap A _ a) (algebraMap A _ b)).symm

variable [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] {P : Pair A} {Q : Pair B}

/-- The morphism induces topological isomorphisms on completed residue fields. -/
def ResidueIsos (f : P.Hom Q) : Prop :=
  ∀ y : spa Q.plus, ∃ e : (residueFieldValuation (f.spaComap y).val).Completion ≃+*
      (residueFieldValuation y.val).Completion,
    Continuous e ∧ Continuous e.symm ∧
    ∀ a, e (residueFieldCompletionMap (f.spaComap y).val a) =
      residueFieldCompletionMap y.val (f.toRingHom a)

theorem ResidueIsos.approx {f : P.Hom Q} (hf : ResidueIsos f) (y : spa Q.plus) (b r : B)
    (hr : y.val.valuation r ≠ 0) :
    ∃ a c : A, y.val.valuation (b * f.toRingHom c - f.toRingHom a) <
      y.val.valuation (r * f.toRingHom c) := by
  obtain ⟨e,he,_,hh⟩ := hf y
  let x := (f.spaComap y).val
  let j := residueFieldCompletionMap y.val
  let D := (residueFieldValuation y.val).Completion
  have hden : DenseRange (fun z : WithVal (residueFieldValuation x) ↦
      e (z : (residueFieldValuation x).Completion)) :=
    e.surjective.denseRange.comp UniformSpace.Completion.denseRange_coe he
  have hopen : IsOpen ((fun z : D ↦ j b - z) ⁻¹'
      {t | Valued.v.restrict t < Valued.v.restrict (j r)}) :=
    (Valued.isOpen_ball D _).preimage (by fun_prop)
  obtain ⟨z,hz⟩ := hden.exists_mem_open hopen ⟨j b, by
    change Valued.v.restrict (j b - j b) < Valued.v.restrict (j r)
    rw [sub_self,map_zero,Valuation.restrict_pos_iff,valued_residueFieldCompletionMap]
    exact pos_iff_ne_zero.mpr hr⟩
  obtain ⟨a,c,hc,heq⟩ := fraction_rep x z
  have hz' : Valued.v (j b - e z) < Valued.v (j r) := Valuation.restrict_lt_iff _ |>.mp hz
  rw [← heq,map_div₀,hh,hh] at hz'
  have hc' : j (f.toRingHom c) ≠ 0 := by
    rw [show j (f.toRingHom c) = _ from (hh c).symm]
    exact (map_ne_zero_iff e e.injective).mpr hc
  refine ⟨a,c,?_⟩
  have hmul := mul_lt_mul_of_pos_right hz'
    (show 0 < Valued.v (j (f.toRingHom c)) from pos_iff_ne_zero.mpr
      ((Valued.v.ne_zero_iff).mpr hc'))
  rw [← map_mul,← map_mul,sub_mul,div_mul_cancel₀ _ hc'] at hmul
  rw [← valued_residueFieldCompletionMap,← valued_residueFieldCompletionMap,
    map_sub,map_mul,map_mul]
  exact hmul

end LocalPerfectoid.ScottishBook.Obstruction
end
