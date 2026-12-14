module

public import LocalPerfectoid.Questions.Q26.TwentySixIntegral
public import TauCeti.Topology.Algebra.Valued.Integer
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
namespace ScottishTwentySix

open TauCeti.Huber IsLocalRing
open scoped NormedField Valued

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

private def up (D : Subring 𝓀[K]) : Subring K :=
  (D.comap (residue 𝒪[K])).map (Subring.subtype 𝒪[K])

private theorem mem_up (D : Subring 𝓀[K]) (x : 𝒪[K]) :
    (x : K) ∈ up D ↔ residue 𝒪[K] x ∈ D := by
  constructor
  · rintro ⟨y,hy,he⟩
    have e : y = x := Subtype.ext he
    exact e ▸ (show residue 𝒪[K] y ∈ D from hy)
  · exact fun h => ⟨x,h,rfl⟩

private theorem up_le (D : Subring 𝓀[K]) : up D ≤ 𝒪[K] := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

private def red (D : Subring 𝓀[K]) : up D →+* D :=
  ((residue 𝒪[K]).comp (Subring.inclusion (up_le D))).codRestrict D
    fun a => (mem_up D (Subring.inclusion (up_le D) a)).mp a.property

private theorem up_closed (D : Subring 𝓀[K]) [IsIntegrallyClosedIn D 𝓀[K]] :
    IsIntegrallyClosedIn (up D) K := by
  apply Subring.isIntegrallyClosedIn_iff.mpr
  intro x hx
  let g := Subring.inclusion (up_le D)
  have hi : IsIntegral 𝒪[K] x :=
    IsIntegral.map_of_comp_eq g (RingHom.id K) rfl hx
  have : IsIntegrallyClosedIn 𝒪[K] K := by
    suffices ∀ E : Subring K, E = powerBoundedSubring K → IsIntegrallyClosedIn E K from
      this _ powerBoundedSubring_eq_integer.symm
    rintro E rfl
    infer_instance
  have hmem : x ∈ 𝒪[K] := Subring.isIntegrallyClosedIn_iff.mp this hi
  let y : 𝒪[K] := ⟨x,hmem⟩
  let _ := g.toAlgebra
  have : IsScalarTower (up D) 𝒪[K] K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hy : IsIntegral (up D) y := IsIntegral.tower_bot (A := 𝒪[K]) Subtype.val_injective hx
  apply (mem_up D y).mpr
  apply Subring.isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn D 𝓀[K])
  exact IsIntegral.map_of_comp_eq (red D) (residue 𝒪[K]) rfl hy

private def pair (D : Subring 𝓀[K]) [IsIntegrallyClosedIn D 𝓀[K]] : Pair K where
  plus := up D
  isRingOfIntegralElements := by
    refine ⟨?_, up_closed D, ?_⟩
    · apply (up D).toAddSubgroup.isOpen_of_mem_nhds (g := 0)
      refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 zero_lt_one) ?_
      intro x hx
      rw [Metric.mem_ball,dist_zero_right] at hx
      let y : 𝒪[K] := ⟨x,Valued.integer.mem_iff_norm_le_one.mpr hx.le⟩
      apply (mem_up D y).mpr
      rw [Valued.integer.residue_eq_zero_iff_norm_lt_one.mpr hx]
      exact D.zero_mem
    · rw [powerBoundedSubring_eq_integer]
      exact up_le D

private theorem lift_unit (S U : Subring 𝓀[K]) (a : S) (ha : (a : 𝓀[K]) ≠ 0)
    (hia : (a : 𝓀[K])⁻¹ ∈ U) :
    ∃ u : up S, red S u = a ∧ ‖(u : K)‖ = 1 ∧ (u : K)⁻¹ ∈ up U := by
  obtain ⟨x,hx⟩ := residue_surjective (R := 𝒪[K]) (a : 𝓀[K])
  have hn : ‖(x : K)‖ = 1 := by
    refine le_antisymm (Valued.integer.mem_iff_norm_le_one.mp x.property) (not_lt.mp ?_)
    intro h
    exact ha (hx.symm.trans (Valued.integer.residue_eq_zero_iff_norm_lt_one.mpr h))
  have hx0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  let y : 𝒪[K] := ⟨(x : K)⁻¹,Valued.integer.mem_iff_norm_le_one.mpr (by rw [norm_inv,hn,inv_one])⟩
  have hxy : y*x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
  have he : residue 𝒪[K] y = (a : 𝓀[K])⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hx,← map_mul,hxy,map_one]
  refine ⟨⟨x,(mem_up S x).mpr (hx.symm ▸ a.property)⟩,Subtype.ext hx,hn,(mem_up U y).mpr ?_⟩
  exact he.symm ▸ hia

open MvPolynomial

theorem data_of_embedding (f : MvPolynomial Bool (ZMod 2) →+* 𝓀[K])
    (hf : Function.Injective f) : Nonempty (Data K) := by
  let R := MvPolynomial Bool (ZMod 2)
  let _ := f.toAlgebra
  have : FaithfulSMul R 𝓀[K] := (faithfulSMul_iff_algebraMap_injective _ _).mpr hf
  have : Module.IsTorsionFree R 𝓀[K] := by infer_instance
  let m := RingHom.ker (constantCoeff : R →+* ZMod 2)
  have : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _
    (fun z => ⟨C z,constantCoeff_C _ _⟩)
  have hxy : IsRelPrime (X false : R) (X true) :=
    prime_X.irreducible.isRelPrime_iff_not_dvd.mpr fun h => Bool.false_ne_true (X_dvd_X.mp h)
  obtain ⟨S,U,V,a,b,P,hS,hU,hV,he,ha,hb,hi,hj,hP,haP,hbP⟩ :=
    residue_data 𝓀[K] (X false : R) (X true) (X_ne_zero _) (X_ne_zero _)
      hxy m (RingHom.mem_ker.mpr (constantCoeff_X _ _)) (RingHom.mem_ker.mpr (constantCoeff_X _ _))
  obtain ⟨u,hu,hnu,hiu⟩ := lift_unit S U a ha hi
  obtain ⟨v,hv,hnv,hiv⟩ := lift_unit S V b hb hj
  refine ⟨pair S,pair U,pair V,u,v,hnu,hnv,?_,hiu,hiv,P.comap (red S),
    hP.comap _,?_,?_,?_⟩
  · change up S = up U ⊓ up V
    rw [he]
    ext x
    by_cases hx : x ∈ 𝒪[K]
    · exact (mem_up _ ⟨x,hx⟩).trans (and_congr (mem_up U ⟨x,hx⟩).symm (mem_up V ⟨x,hx⟩).symm)
    · exact iff_of_false (fun h => hx (up_le _ h)) (fun h => hx (up_le U h.1))
  · exact show red S u ∈ P from hu.symm ▸ haP
  · exact show red S v ∈ P from hv.symm ▸ hbP
  · intro z hz
    have hz' : red S z = 0 := Subtype.ext (Valued.integer.residue_eq_zero_iff_norm_lt_one.mpr hz)
    change red S z ∈ P
    rw [hz']
    exact P.zero_mem

end
end ScottishTwentySix
