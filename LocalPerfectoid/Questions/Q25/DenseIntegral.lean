module
public import TauCeti.RingTheory.Huber.Pair.Finite.MonicRelation
import TauCeti.RingTheory.Huber.UnitGroup

/-! # Finite type and density of integral elements on the plus ring -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Descent
open TauCeti TauCeti.Huber Polynomial Topology

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [CompleteSpace A] [T0Space A] [IsTateRing A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] [T2Space B]
    {S : Pair A} {T : Pair B} {φ : S.Hom T}

/-- A topologically finite type morphism of Tate pairs is finite if
the elements integral over the source plus ring are dense in the
target plus ring. Approximation modulo topological nilpotents suffices. -/
theorem finite_dense (hf : φ.IsTopologicallyFiniteType)
    (h : (T.plus : Set B) ⊆ closure (integralClosure (S.plus.map φ.toRingHom) B : Set B)) :
    φ.IsFinite := by
  obtain ⟨n, π, hπ, hf'⟩ := hf.exists_isQuotientMapping_one_weight
  apply (Pair.Hom.isFinite_iff_forall_exists_monic hπ hf').mpr
  intro i
  let x := π.toRingHom (Pair.polydiscVar n A i)
  have hx : x ∈ T.plus := π.map_mem_plus _ (S.polydiscVar_mem_polydiscPlus n i)
  have hv : {y : B | IsTopologicallyNilpotent (x - y)} ∈ 𝓝 x := by
    apply (isOpen_setOf_isTopologicallyNilpotent.preimage
      (continuous_const.sub continuous_id)).mem_nhds
    simp [x, IsTopologicallyNilpotent.zero]
  obtain ⟨y, hy, hm⟩ := mem_closure_iff_nhds.mp (h hx) _ hv
  have hy' : IsTopologicallyNilpotent (x - y) := hy
  have hyT : y ∈ T.plus := φ.mem_plus_of_isIntegral hm
  let ρ : S.plus →+* S.plus.map φ.toRingHom :=
    φ.toRingHom.restrict _ _ fun a ha ↦ Subring.mem_map.mpr ⟨a, ha, rfl⟩
  have hρ : Function.Surjective ρ := by
    rintro ⟨_, a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  obtain ⟨p, hp, he⟩ := (show IsIntegral (S.plus.map φ.toRingHom) y from hm)
  obtain ⟨q, rfl, -, hq⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective hρ p) hp
  refine ⟨q.map S.plus.subtype, hq.map _, fun j ↦ by simp [coeff_map], ?_⟩
  let σ : S.plus →+* T.plus := φ.toRingHom.restrict _ _ φ.map_mem_plus
  let r := q.map σ
  have eq (t : T.plus) : (r.eval t).val =
      (q.map S.plus.subtype).eval₂ φ.toRingHom (t : B) := by
    change T.plus.subtype (r.eval t) = _
    rw [show r = q.map σ from rfl, eval_map, hom_eval₂, eval₂_map]
    rfl
  have hz : (r.eval ⟨y, hyT⟩).val = 0 := by
    rw [eq, eval₂_map]
    rw [eval₂_map] at he
    exact he
  obtain ⟨z, hz'⟩ := Polynomial.sub_dvd_eval_sub (⟨x, hx⟩ : T.plus) ⟨y, hyT⟩ r
  have hh := congrArg T.plus.subtype hz'
  change (r.eval ⟨x, hx⟩).val - (r.eval ⟨y, hyT⟩).val = (x - y) * z.val at hh
  rw [hz, sub_zero, eq, mul_comm] at hh
  change IsTopologicallyNilpotent ((q.map S.plus.subtype).eval₂ φ.toRingHom x)
  rw [hh]
  exact (T.isRingOfIntegralElements.isPowerBounded_of_mem
    z.property).isTopologicallyNilpotent_mul hy'

end ScottishTwentyFive.Eventual.Descent
end
