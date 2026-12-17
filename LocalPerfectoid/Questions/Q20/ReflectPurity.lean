module
public import LocalPerfectoid.Questions.Q20.IntegralMaps
public import TauCeti.RingTheory.Perfectoid.Pair

/-! # Reflecting a Frobenius test along a topological embedding -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open TauCeti TauCeti.Huber TauCeti.Perfectoid Function Topology

variable {B E : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
    [IsTopologicalRing E] [IsTateRing E] {j : B →+* E}

local notation "V" => powerBoundedSubring B
local notation "T" => powerBoundedSubring E

def pbMap (hj : Continuous j) : V →+* T :=
  (j.comp (V).subtype).codRestrict (T) fun x ↦
    mem_powerBoundedSubring.mpr <|
    (mem_powerBoundedSubring.mp x.property).map_of_isTateRing hj.continuousAt

omit [IsUniformAddGroup B] [IsUniformAddGroup E] in
lemma pbMap_apply (hj : Continuous j) (x : V) : (pbMap hj x : E) = j x := rfl

omit [IsUniformAddGroup B] [IsUniformAddGroup E] in
lemma reflect_dvd (hj : IsEmbedding j) {a b : V} (ha : IsUnit (a : B))
    (h : pbMap hj.continuous a ∣ pbMap hj.continuous b) : a ∣ b := by
  obtain ⟨v, hv⟩ := h
  have he : j b = j a * v := congrArg Subtype.val hv
  let c : B := ↑ha.unit⁻¹ * b
  have hc : (a : B) * c = b := ha.unit.mul_inv_cancel_left _
  have hev : j c = v := by
    apply (ha.map j).mul_left_cancel
    rw [← map_mul, hc, he]
  have hcp : c ∈ V := mem_powerBoundedSubring.mpr <|
    pb_reflect hj.isInducing (by rw [hev]; exact mem_powerBoundedSubring.mp v.property)
  exact ⟨⟨c, hcp⟩, Subtype.ext hc.symm⟩

variable [CompleteSpace B] [T2Space B] [IsUniform B] [CompleteSpace E] [T2Space E]
  {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p E]

/-- Modulo t there is no need for a coherent choice of lifts. It suffices
that each approximate p-th root from the larger ring descends separately. -/
theorem perfectoid_of_lifts (hj : IsEmbedding j)
    (t : V) (ht : IsPseudoUniformizer (t : B)) (hd : (t ^ p) ^ p ∣ (p : V))
    (hl : ∀ (x : B) (y z : T),
      (y : E) ^ p - j x = (j ((t : B) ^ p)) ^ p * (z : E) →
      ∃ (a : B) (w : T), (y : E) = j a + j t * w) :
    IsPerfectoidTateRing p B := by
  have ht' : t ^ p ∣ (p : V) := (dvd_pow_self (t ^ p) hp.out.ne_zero).trans hd
  apply IsPerfectoidTateRing.of_bijective_frobeniusModPow
    (isOpen_powerBoundedSubring B) IsUniform.isBounded_powerBoundedSubring ht ht'
  constructor
  · rw [frobeniusModPow_injective_iff]
    intro x hx
    exact (IsIntegrallyClosedIn.pow_dvd_pow_iff hp.out.ne_zero
      (show IsUnit (algebraMap (V) B t) from ht.isUnit)).mp hx
  rw [frobeniusModPow_surjective_iff]
  intro x
  let f := pbMap hj.continuous
  have hf : (f t) ^ p ∣ (p : T) := by simpa only [map_pow, map_natCast] using map_dvd f ht'
  have hf' : ((f t) ^ p) ^ p ∣ (p : T) := by simpa only [map_pow, map_natCast] using map_dvd f hd
  have htE : IsPseudoUniformizer (((f t) ^ p : T) : E) :=
    isPseudoUniformizer_iff.mpr ⟨(ht.isUnit.map j).pow _, (ht.map hj.continuous
      ).isTopologicallyNilpotent.pow hp.out.ne_zero⟩
  have hF := (isRingOfIntegralElements_powerBoundedSubring E).bijective_frobeniusModPow htE hf'
  obtain ⟨y, z, he⟩ := (frobeniusModPow_surjective_iff hf').mp hF.2 (f x)
  have h₁ : (y : E) ^ p - j x = (j ((t : B) ^ p)) ^ p * ((-z : T) : E) := by
    have h₂ := congrArg Subtype.val he
    change j x - (y : E) ^ p = ((j t) ^ p) ^ p * (z : E) at h₂
    rw [Subring.coe_neg, map_pow, mul_neg, ← h₂, neg_sub]
  obtain ⟨a, w, ha⟩ := hl x y (-z) h₁
  have hpw : IsPowerBounded (j a) := by
    rw [show j a = (y : E) - j t * w from eq_sub_of_add_eq ha.symm]
    exact mem_powerBoundedSubring.mp (sub_mem y.property (mul_mem (f t).property w.property) :
      (y : E) - (f t : E) * w ∈ (T))
  let b : V := ⟨a, mem_powerBoundedSubring.mpr (pb_reflect hj.isInducing hpw)⟩
  have hy : y - f b = f t * w := by
    apply Subtype.ext
    exact sub_eq_iff_eq_add'.mpr ha
  have hh : Ideal.Quotient.mk (Ideal.span {f t}) y = Ideal.Quotient.mk _ (f b) :=
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨w, hy⟩)
  have hh' := congrArg (frobeniusModPow p hf) hh
  rw [frobeniusModPow_mk, frobeniusModPow_mk] at hh'
  have hh'' := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hh')
  refine ⟨b, reflect_dvd hj (show IsUnit ((t ^ p : V) : B) from ht.isUnit.pow _) ?_⟩
  change f (t ^ p) ∣ f (x - b ^ p)
  rw [map_pow, map_sub, map_pow, ← sub_add_sub_cancel _ (y ^ p), he]
  exact dvd_add ((dvd_pow_self _ hp.out.ne_zero).mul_right _) hh''

end ScottishTwenty.Purity
end
