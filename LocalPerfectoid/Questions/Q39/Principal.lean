module
public import LocalPerfectoid.Questions.Q39.Acyclic

/-! # Finite intersections and principal sections on a thickened model -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Center.Fibre
open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry TauCeti.Huber
open scoped Classical
universe v
variable {B : Type v} [CommRing B] {R : Subring B} {π : R} {i : Model π}

theorem chart_intersection (d e : i.I) (a : C d) :
    ∃ b : C d, chartOpen d a ⊓ chartOpen e 1 = chartOpen d b := by
  obtain ⟨r, hr⟩ := divides d.property e.property
  refine ⟨a * r, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨p, hp, ha⟩, he⟩
    exact principal_mul ⟨p, hp, ha⟩ ⟨p, hp, ratio_out hp (active he) hr.symm⟩
  rintro ⟨p, hp, ha⟩
  exact ⟨⟨p, hp, fun h ↦ ha (by rw [mul_comm]; exact p.asIdeal.mul_mem_left r h)⟩,
    (mem_principal_one ..).mpr (y.changeChart d e p hp r hr.symm
      (fun h ↦ ha (p.asIdeal.mul_mem_left a h)))⟩

theorem finset_intersection {α : Type*} (f : α → i.I) (s : Finset α) (hs : s.Nonempty) :
    ∃ (d : i.I) (a : C d), s.inf (fun t ↦ chartOpen (f t) 1) = chartOpen d a := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert x s hx ih =>
    by_cases h : s.Nonempty
    · obtain ⟨d, a, ha⟩ := ih h
      obtain ⟨b, hb⟩ := chart_intersection d (f x) a
      exact ⟨d, b, by rw [Finset.inf_insert, ha, inf_comm, hb]⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    exact ⟨f x, 1, by simp⟩

variable [TopologicalSpace B] [IsTopologicalRing B] (hπ : IsPseudoUniformizer (π : B))
    (ho : IsOpen (R : Set B)) {n : ℕ} (hn : n ≠ 0)

include hπ ho hn in
theorem acyclic_intersection {α : Type*} (f : α → i.I)
    (s : Finset α) (hs : s.Nonempty) (q : ℕ) :
    Subsingleton ((additiveSheaf n i).H' (q + 1) (s.inf (fun t ↦ chartOpen (f t) 1))) := by
  obtain ⟨d, a, ha⟩ := finset_intersection f s hs
  rw [ha]
  exact acyclic_chart hπ ho d hn a q

omit [TopologicalSpace B] [IsTopologicalRing B] in
theorem regular_principal (n : ℕ) (d : i.I) (a : C d) (z : Thick n d) :
    (regular n i).pred (fun y : chartOpen d a ↦ thickEval n (active y.property) z) := by
  obtain ⟨b, rfl⟩ := reduce_surj n d z
  refine TopCat.PrelocalPredicate.sheafifyOf (P := fractions n i)
    ⟨d, b, 1, fun y ↦ ⟨(mem_principal_one ..).mpr (active y.property), ?_⟩⟩
  rw [map_one, one_mul]
  rfl

def toPrincipal (n : ℕ) (d : i.I) (a : C d) :
    Thick n d →+* sections n (chartOpen d a) where
  toFun z := ⟨fun y ↦ thickEval n (active y.property) z, regular_principal n d a z⟩
  map_add' z w := Subtype.ext (funext fun y ↦ (thickEval n (active y.property)).map_add z w)
  map_mul' z w := Subtype.ext (funext fun y ↦ (thickEval n (active y.property)).map_mul z w)
  map_zero' := Subtype.ext (funext fun y ↦ (thickEval n (active y.property)).map_zero)
  map_one' := Subtype.ext (funext fun y ↦ (thickEval n (active y.property)).map_one)

private theorem principalLocalization_aux {A T : Type v} [CommRing A] [CommRing T]
    (f : A →+* T) (a : A)
    (E : T ≃+* (Spec.structureSheaf A).obj.obj (op (PrimeSpectrum.basicOpen a)))
    (he : ∀ b, E (f b) = algebraMap A _ b) :
    letI := f.toAlgebra; IsLocalization.Away a T := by
  let := f.toAlgebra
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers a)
    (AlgEquiv.ofCommutes E he).symm

include hπ ho hn in
theorem principalLocalization_of_eval (d : i.I) (a : C d) (U : Opens (Fibre i))
    (hU : U = chartOpen d a)
    (f : Thick n d →+* sections n U)
    (hf : ∀ (y : U) (hy : (y.val.coord d).isSome) (z : C d),
      (f (reduceChart n d z)).val y = atMod n hy z) :
    letI := f.toAlgebra
    IsLocalization.Away (reduceChart n d a) ↥(sections n U) := by
  have he := hU.trans (thickOpen_basic hπ ho d hn a).symm
  clear hU
  subst U
  let V := PrimeSpectrum.basicOpen (reduceChart n d a)
  refine principalLocalization_aux f (reduceChart n d a) (chartComparison hπ ho d hn V) ?_
  intro b
  obtain ⟨z, rfl⟩ := reduce_surj n d b
  apply Subtype.ext
  funext p
  exact (thickStalk hπ ho d hn p.val).symm_apply_eq.mpr
    ((hf (thickOpenEquiv hπ ho d hn V p) (thickChart_active hπ ho d hn p.val) z).trans
      (thickStalk_reduce hπ ho d hn p.val z).symm)

include hπ ho hn in
theorem principalLocalization (d : i.I) (a : C d) :
    letI := (toPrincipal n d a).toAlgebra
    IsLocalization.Away (reduceChart n d a) ↥(sections n (chartOpen d a)) :=
  principalLocalization_of_eval hπ ho hn d a _ rfl _ (fun _ _ _ ↦ rfl)

end ScottishThirtyNine.Charts.Center.Fibre
end
