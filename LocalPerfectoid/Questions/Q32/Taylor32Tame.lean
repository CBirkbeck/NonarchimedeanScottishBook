module
public import LocalPerfectoid.Questions.Q32.Taylor32
public import LocalPerfectoid.Questions.Q32.Desc32Tower

/-!
# Endomorphisms converging uniformly on bounded sets

The near-identity condition may be checked on any open ring of definition.
We use the same test on completions and on further rational charts.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.ScottishBook.Taylor32
open TauCeti.Huber TauCeti.Perfectoid Filter Topology
open scoped Pointwise

variable {I : Type} {l : Filter I}
    {D : Type} [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D]
    {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
set_option maxHeartbeats 800000

omit [IsTateRing D] in
theorem pb_map {f : B →+* D} (hf : Continuous f) {x : B} (hx : IsPowerBounded x) :
    IsPowerBounded (f x) := by
  obtain ⟨π,hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
  exact IsPowerBounded.map_of_isPseudoUniformizer hπ hf.continuousAt hx

/-- Congruence of the two maps on bounded inputs is multiplicatively stable. -/
def congruent (φ : D →+* D) (w : D) : Subring D where
  carrier := {x | IsPowerBounded x ∧ IsPowerBounded (φ x) ∧ IsPowerBounded (w*(x - φ x))}
  zero_mem' := by simp only [Set.mem_ofPred_eq,map_zero,sub_self,mul_zero]; exact ⟨isPowerBounded_zero,
    isPowerBounded_zero,isPowerBounded_zero⟩
  one_mem' := by simp only [Set.mem_ofPred_eq,map_one,sub_self,mul_zero]; exact ⟨isPowerBounded_one,
    isPowerBounded_one,isPowerBounded_zero⟩
  add_mem' := by
    rintro x y ⟨hx,hx',ex⟩ ⟨hy,hy',ey⟩
    rw [Set.mem_ofPred_eq,map_add,add_sub_add_comm,mul_add]
    exact ⟨hx.add hy,hx'.add hy',ex.add ey⟩
  neg_mem' := by
    rintro x ⟨hx,hx',ex⟩
    rw [Set.mem_ofPred_eq,map_neg]
    exact ⟨hx.neg,hx'.neg,by rw [← neg_sub_neg,neg_neg,neg_neg,← neg_sub x, mul_neg]; exact ex.neg⟩
  mul_mem' := by
    rintro x y ⟨hx,hx',ex⟩ ⟨hy,hy',ey⟩
    rw [Set.mem_ofPred_eq,map_mul]
    refine ⟨hx.mul hy,hx'.mul hy',?_⟩
    rw [show w * (x * y - φ x * φ y) = w * (x - φ x) * y + φ x * (w * (y - φ y)) by ring]
    exact (ex.mul hy).add (hx'.mul ey)

theorem closed_congruent {φ : D →+* D} (h : Continuous φ) (w : D) :
    IsClosed (congruent φ w : Set D) := by
  have h₀ : IsClosed (powerBoundedSubring D : Set D) :=
    (powerBoundedSubring D).toAddSubgroup.isClosed_of_isOpen (isOpen_powerBoundedSubring D)
  rw [show (congruent φ w : Set D) = (powerBoundedSubring D : Set D) ∩
    (φ ⁻¹' (powerBoundedSubring D : Set D) ∩ (fun z => w*(z-φ z)) ⁻¹'
      (powerBoundedSubring D : Set D)) by
    ext z
    simp only [Set.mem_inter_iff,Set.mem_preimage, SetLike.mem_coe,mem_powerBoundedSubring]
    rfl]
  exact h₀.inter ((h₀.preimage h).inter
    (h₀.preimage (continuous_const.mul (continuous_id.sub h) :
      Continuous fun z => w * (z - φ z))))

def SmallOn (l : Filter I) (φ : I → D →+* D) (S : Set D) : Prop :=
  ∀ w : D, ∀ᶠ i in l, S ⊆ (congruent (φ i) w : Set D)

def Tame (l : Filter I) (φ : I → D →+* D) (π : D) : Prop :=
  IsPseudoUniformizer π ∧ (∀ᶠ i in l, Continuous (φ i) ∧ φ i π = π) ∧
    SmallOn l φ (powerBoundedSubring D)

variable {φ : I → D →+* D} {π : D}

theorem tame_of_smallOn [IsUniform D] (hp : IsPseudoUniformizer π)
    (hc : ∀ᶠ i in l, Continuous (φ i) ∧ φ i π = π)
    {S : Set D} (hs : S ∈ 𝓝 (0 : D)) (h : SmallOn l φ S) : Tame l φ π := by
  refine ⟨hp,hc,fun w => ?_⟩
  obtain ⟨m,hm⟩ := IsBounded.exists_pow_mul_subset
    IsUniform.isBounded_powerBoundedSubring hp.isTopologicallyNilpotent hs
  filter_upwards [hc,h (w * (↑hp.isUnit.unit⁻¹ : D)^m)] with i hi H
  intro z hz
  have he := (H (hm (Set.mul_mem_mul (Set.mem_singleton _) hz))).2.2
  change IsPowerBounded (w * (↑hp.isUnit.unit⁻¹ : D)^m * (π^m*z - φ i (π^m*z))) at he
  rw [map_mul,map_pow,hi.2,← mul_sub,← mul_assoc,mul_assoc w,← mul_pow,
    hp.isUnit.val_inv_mul,one_pow,mul_one] at he
  exact ⟨mem_powerBoundedSubring.mp hz,pb_map hi.1 (mem_powerBoundedSubring.mp hz),he⟩

theorem Tame.fixed (h : Tame l φ π) (z w : D) :
    ∀ᶠ i in l, IsPowerBounded (w * (z - φ i z)) := by
  obtain ⟨m,hm⟩ := (h.1.isTopologicallyNilpotent.mul_const z |>.eventually_mem
    (by rw [zero_mul]; exact (isOpen_powerBoundedSubring D).mem_nhds (zero_mem _))).exists
  filter_upwards [h.2.1,h.2.2 (w * (↑h.1.isUnit.unit⁻¹ : D)^m)] with i hi H
  have he := (H hm).2.2
  change IsPowerBounded (w * (↑h.1.isUnit.unit⁻¹ : D)^m * (π^m*z - φ i (π^m*z))) at he
  rw [map_mul,map_pow,hi.2,← mul_sub,← mul_assoc,mul_assoc w,← mul_pow,
    h.1.isUnit.val_inv_mul,one_pow,mul_one] at he
  exact he

theorem Tame.image (h : Tame l φ π) {f : D →+* B} (hf : Continuous f) (w : B) :
    ∀ᶠ i in l, ∀ z : D, IsPowerBounded z → IsPowerBounded (w * (f z - f (φ i z))) := by
  have hp := IsPseudoUniformizer.map hf h.1
  have hg := hp.isTopologicallyNilpotent.mul_const w
  rw [zero_mul] at hg
  obtain ⟨m,hm⟩ := (hg.eventually_mem ((isOpen_powerBoundedSubring B).mem_nhds (zero_mem _))).exists
  filter_upwards [h.2.2 ((↑h.1.isUnit.unit⁻¹ : D)^m)] with i H
  intro z hz
  have he := (mem_powerBoundedSubring.mp hm).mul
    (pb_map hf (H (mem_powerBoundedSubring.mpr hz)).2.2)
  change IsPowerBounded ((f π ^ m * w) * f ((↑h.1.isUnit.unit⁻¹ : D)^m * (z - φ i z))) at he
  rw [mul_comm _ w,map_mul,map_sub,← mul_assoc,mul_assoc w,← map_pow,← map_mul,
    ← mul_pow,h.1.isUnit.mul_val_inv,one_pow,map_one,mul_one] at he
  exact he


theorem Tame.image_fixed (h : Tame l φ π) {f : D →+* B} (hf : Continuous f) (z : D) (w : B) :
    ∀ᶠ i in l, IsPowerBounded (w * (f z - f (φ i z))) := by
  have hp := IsPseudoUniformizer.map hf h.1
  have hg := hp.isTopologicallyNilpotent.mul_const w
  rw [zero_mul] at hg
  obtain ⟨m,hm⟩ := (hg.eventually_mem ((isOpen_powerBoundedSubring B).mem_nhds (zero_mem _))).exists
  filter_upwards [h.fixed z ((↑h.1.isUnit.unit⁻¹ : D)^m)] with i H
  have he := (mem_powerBoundedSubring.mp hm).mul (pb_map hf H)
  change IsPowerBounded ((f π ^ m * w) * f ((↑h.1.isUnit.unit⁻¹ : D)^m * (z - φ i z))) at he
  rw [mul_comm _ w,map_mul,map_sub,← mul_assoc,mul_assoc w,← map_pow,← map_mul,
    ← mul_pow,h.1.isUnit.mul_val_inv,one_pow,map_one,mul_one] at he
  exact he

end LocalPerfectoid.ScottishBook.Taylor32
