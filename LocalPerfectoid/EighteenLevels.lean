module

public import TauCeti.RingTheory.Huber.Subring
public import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Existence

/-!
# Approximation on finite levels of a tower

The complete uniform Tate ring B realizes the spectral completion.
The levels are closed subrings of B with dense union, as for any tower of
complete uniform Banach rings with spectrally isometric transition maps.
No Galois, smoothness, or finite étaleness hypotheses are needed for the
criterion. In particular it applies to completed trivializing towers of
local systems.

Both the pseudouniformizer and its inverse belong to one finite level.
We include extra divisibility in order to use a fixed degree p auxiliary
finite étale algebra in the trace criterion.
-/

@[expose] public section
namespace ScottishEighteen
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter
noncomputable section

variable {B : Type*} [CommRing B] [UniformSpace B]
  [IsTopologicalRing B] [IsTateRing B]

/-- Finite-level power-bounded elements, with the induced topology. -/
abbrev integers (A : Subring B) : Subring A := (powerBoundedSubring B).comap A.subtype

/-- All conditions refer to the indicated level, including the inverse
and the quotient of p by the given power. -/
def Small (p : ℕ) (A : Subring B) (π : B) : Prop :=
  π ∈ A ∧ IsTopologicallyNilpotent π ∧ (∃ v ∈ A, π * v = 1) ∧
    ∃ u ∈ A, u ∈ powerBoundedSubring B ∧ (p : B) = π^(2*p+2) * u

theorem Small.mono {p : ℕ} {A A' : Subring B} {π : B}
    (h : Small p A π) (e : A ≤ A') : Small p A' π := by
  obtain ⟨hπ,ht,⟨v,hv,hve⟩,u,hu,hbu,he⟩ := h
  exact ⟨e hπ,ht,⟨v,e hv,hve⟩,u,e hu,hbu,he⟩

theorem Small.isPU {p : ℕ} {A : Subring B} {π : B} (h : Small p A π) :
    IsPseudoUniformizer π := by
  obtain ⟨_,ht,⟨v,_,hv⟩,_⟩ := h
  exact isPseudoUniformizer_iff.mpr ⟨IsUnit.of_mul_eq_one v hv,ht⟩

theorem Small.mem_pb {p : ℕ} {A : Subring B} {π : B} (h : Small p A π) :
    π ∈ powerBoundedSubring B :=
  mem_powerBoundedSubring.mpr (IsPowerBounded.of_isTopologicallyNilpotent h.isPU.isTopologicallyNilpotent)

theorem Small.dvd {p : ℕ} {A : Subring B} {π : B} (h : Small p A π) :
    (⟨π,h.mem_pb⟩ : powerBoundedSubring B)^(2*p+2) ∣ (p : powerBoundedSubring B) := by
  obtain ⟨u,_,hu,he⟩ := h.2.2.2
  exact ⟨⟨u,hu⟩, Subtype.ext he⟩

/-- Approximation at a higher finite level, expressed without division in B. -/
def LevelRoots (p : ℕ) (L : ℕ → Subring B) (n : ℕ) (π : B) (k : ℕ) : Prop :=
  ∀ i ≥ n, ∀ a ∈ L i, a ∈ powerBoundedSubring B →
    ∃ j ≥ i, ∃ b ∈ L j, b ∈ powerBoundedSubring B ∧
      ∃ c ∈ L j, c ∈ powerBoundedSubring B ∧ a - b^p = π^k * c

variable (p : ℕ) (L : ℕ → Subring B) (hL : Monotone L)
  (hc : ∀ n, IsClosed (L n : Set B)) (hd : Dense (⋃ n, (L n : Set B)))

include hd in
theorem approx_at_level (a w : powerBoundedSubring B) (hw : IsUnit (w : B)) :
    ∃ i, ∃ b : powerBoundedSubring B, (b : B) ∈ L i ∧ w ∣ b - a := by
  have ho : IsOpen {x : B | x - (a:B) ∈ (fun t : B ↦ (w:B) * t) ''
      (powerBoundedSubring B : Set B)} :=
    (hw.isOpenMap_smul _ (isOpen_powerBoundedSubring B)).preimage
      (continuous_id.sub continuous_const)
  obtain ⟨b,hb,k,hk,he⟩ := hd.exists_mem_open ho
    ⟨a,0,(powerBoundedSubring B).zero_mem,by simp⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hb
  change (w:B) * k = b - (a:B) at he
  have hpb : b ∈ powerBoundedSubring B := by
    rw [← sub_add_cancel b (a:B), ← he]
    exact (powerBoundedSubring B).add_mem
      ((powerBoundedSubring B).mul_mem w.property hk) a.property
  exact ⟨i,⟨b,hpb⟩,hi,⟨k,hk⟩,Subtype.ext he.symm⟩

theorem integers_integrallyClosed (A : Subring B) (x : A)
    (hx : IsIntegral (integers A) x) : x ∈ integers A := by
  let φ : integers A →+* powerBoundedSubring B :=
    (A.subtype.comp (integers A).subtype).codRestrict _ (fun y ↦ y.property)
  obtain ⟨r,hr⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp
    (IsIntegral.map_of_comp_eq φ A.subtype rfl hx)
  change (x:B) ∈ powerBoundedSubring B
  exact (show (r:B) = (x:B) from hr) ▸ r.property

theorem integers_eq {p : ℕ} {A : Subring B} [NonarchimedeanAddGroup A] {π : B}
    (h : Small p A π) : integers A = powerBoundedSubring A :=
  (A.powerBoundedSubring_eq_comap h.isPU h.1).symm

include hd hc hL in
theorem inverse_at_level {a : B} {i : ℕ} (ha : a ∈ L i) (hu : IsUnit a) :
    ∃ j ≥ i, ∃ v ∈ L j, a * v = 1 := by
  have ho : IsOpen {x : B | IsTopologicallyNilpotent (1 - a*x)} :=
    isOpen_setOf_isTopologicallyNilpotent.preimage
      (continuous_const.sub (continuous_const.mul continuous_id))
  obtain ⟨x,hx,ht⟩ := hd.exists_mem_open ho ⟨↑hu.unit⁻¹,by
    rw [Set.mem_ofPred_eq,hu.mul_val_inv,sub_self]; exact IsTopologicallyNilpotent.zero⟩
  obtain ⟨m,hxm⟩ := Set.mem_iUnion.mp hx
  let j := max i m
  have ha' : a ∈ L j := hL (le_max_left ..) ha
  have hx' : x ∈ L j := hL (le_max_right ..) hxm
  let t := 1 - a*x
  have htm : t ∈ L j := (L j).sub_mem (L j).one_mem ((L j).mul_mem ha' hx')
  let v : B := ↑hu.unit⁻¹
  have hv : a*v = 1 := hu.mul_val_inv
  refine ⟨j, le_max_left ..,v,?_,hv⟩
  have h0 : Tendsto (fun n : ℕ ↦ t ^ n) atTop (𝓝 0) := ht
  have h1 : Tendsto (fun n : ℕ ↦ (1 - t^n) * v) atTop (𝓝 v) := by
    simpa using ((tendsto_const_nhds (x := (1:B))).sub h0).mul_const v
  refine (hc j).mem_of_tendsto h1 (.of_forall fun n ↦ ?_)
  change (1 - t^n) * v ∈ L j
  rw [← geom_sum_mul_neg, mul_assoc, show 1-t = a*x from sub_sub_cancel _ _,
    mul_right_comm a x v,hv,one_mul]
  exact (L j).mul_mem ((L j).sum_mem fun k _ ↦ (L j).pow_mem htm k) hx'

variable [IsUniformAddGroup B] [T2Space B] [CompleteSpace B] [IsUniform B] [hp : Fact p.Prime]

include hd hc hL in
theorem exists_small [IsPerfectoidTateRing p B] : ∃ n π, Small p (L n) π := by
  obtain ⟨W⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := B)
  let w := W.rootPB 2
  have hw : IsPseudoUniformizer (w : B) := by
    rw [show w = _ from rfl, W.coe_rootPB]
    exact W.isPseudoUniformizer_root _
  have hdv : w ^ (2*p+2) ∣ (p : powerBoundedSubring B) := by
    have hl : 2*p+2 ≤ p*p*p := by
      have h := hp.out.two_le
      nlinarith [Nat.mul_le_mul_right p h, Nat.mul_le_mul_right (p*p) h]
    refine (pow_dvd_pow w hl).trans ?_
    rw [pow_mul, pow_mul, show w ^ p = W.rootPB 1 from W.rootPB_succ_pow 1, W.rootPB_succ_pow 0]
    exact W.rootPB_pow_dvd 0
  obtain ⟨i,y,hyi,z,hz⟩ := approx_at_level L hd w (w^2) (hw.isUnit.pow 2)
  have := IsUniform.isAdicComplete_span_singleton w hw
  have hj := IsAdicComplete.le_jacobson _ (Ideal.mem_span_singleton_self w)
  have hu := Ring.mem_jacobson_iff.mp hj z
  have hy : w * (w * z + 1) = y := by
    rw [mul_add, ← mul_assoc, ← sq, ← hz, mul_one, sub_add_cancel]
  have hass : Associated w y := ⟨hu.unit,hy⟩
  have hyp : IsPseudoUniformizer (y : B) := by
    rw [← hy, Subring.coe_mul]
    refine isPseudoUniformizer_iff.mpr
      ⟨hw.isUnit.mul (hu.map (powerBoundedSubring B).subtype), ?_⟩
    rw [mul_comm]
    exact (mem_powerBoundedSubring.mp (w*z+1).property).isTopologicallyNilpotent_mul
      hw.isTopologicallyNilpotent
  obtain ⟨n,hin,v,hv,he⟩ := inverse_at_level L hL hc hd hyi hyp.isUnit
  obtain ⟨r,hr⟩ := hass.pow_pow.dvd_iff_dvd_left.mp hdv
  refine ⟨n,y,hL hin hyi,hyp.isTopologicallyNilpotent,⟨v,hv,he⟩,r,?_,r.property,
    congrArg Subtype.val hr⟩
  have hm : (p : B) = (y:B)^(2*p+2) * (r:B) := congrArg Subtype.val hr
  have heq : (p : B) * v^(2*p+2) = (r:B) := by
    rw [hm,mul_right_comm,← mul_pow,he,one_pow,one_mul]
  rw [← heq]
  exact (L n).mul_mem (natCast_mem (L n) p) ((L n).pow_mem hv _)

omit [IsUniform B] in
include hd hL in
theorem roots_at_levels [IsPerfectoidTateRing p B] {n : ℕ} {π : B}
    (h : Small p (L n) π) {k : ℕ} (hk : k ≤ 2*p+2) : LevelRoots p L n π k := by
  intro i hi a ha hb
  let w : powerBoundedSubring B := ⟨π,h.mem_pb⟩
  let x : powerBoundedSubring B := ⟨a,hb⟩
  obtain ⟨b,hb'⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) x
  obtain ⟨m,y,hym,hy⟩ := approx_at_level L hd b (w^k) (h.isPU.isUnit.pow k)
  have he : w^k ∣ x - y^p := by
    have h₁ := ((pow_dvd_pow w hk).trans h.dvd).trans hb'
    have h₂ := hy.trans (sub_dvd_pow_sub_pow y b p)
    simpa using dvd_sub h₁ h₂
  obtain ⟨c,hc⟩ := he
  let j := max i m
  refine ⟨j,le_max_left ..,y,hL (le_max_right ..) hym,y.property,c,?_,c.property,
    congrArg Subtype.val hc⟩
  obtain ⟨v,hv,hve⟩ := h.2.2.1
  have hc' : a - (y:B)^p = π^k * (c:B) := congrArg Subtype.val hc
  have he' : (a - (y:B)^p) * v^k = (c:B) := by
    rw [hc',mul_right_comm,← mul_pow,hve,one_pow,one_mul]
  rw [← he']
  exact (L j).mul_mem ((L j).sub_mem (hL (le_max_left ..) ha)
    ((L j).pow_mem (hL (le_max_right ..) hym) p)) ((L j).pow_mem
      (hL (hi.trans (le_max_left ..)) hv) k)

include hd hL in
theorem perfectoid_of_levelRoots {n : ℕ} {π : B} (h : Small p (L n) π)
    (hr : LevelRoots p L n π p) : IsPerfectoidTateRing p B := by
  let w : powerBoundedSubring B := ⟨π,h.mem_pb⟩
  refine IsPerfectoidTateRing.of_surjective w h.isPU
    ((pow_dvd_pow w (show p ≤ 2*p+2 by omega)).trans h.dvd) fun x ↦ ?_
  obtain ⟨m,y,hym,hy⟩ := approx_at_level L hd x (w^p) (h.isPU.isUnit.pow p)
  obtain ⟨j,_,b,_,hb,c,_,hc,he⟩ :=
    hr (max n m) (le_max_left ..) y (hL (le_max_right ..) hym) y.property
  let z : powerBoundedSubring B := ⟨b,hb⟩
  have h' : w^p ∣ y - z^p := ⟨⟨c,hc⟩,Subtype.ext he⟩
  exact ⟨z,by simpa using dvd_sub h' hy⟩

include hd hL hc in
theorem perfectoid_iff_levels : IsPerfectoidTateRing p B ↔
    ∃ n π, Small p (L n) π ∧ LevelRoots p L n π p := by
  constructor
  · intro _
    obtain ⟨n,π,h⟩ := exists_small p L hL hc hd
    exact ⟨n,π,h,roots_at_levels p L hL hd h (by omega)⟩
  · rintro ⟨n,π,h,hr⟩
    exact perfectoid_of_levelRoots p L hL hd h hr

end
end ScottishEighteen
