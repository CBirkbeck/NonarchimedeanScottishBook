module

public import LocalPerfectoid.Shared.Fibres
public import TauCeti.RingTheory.Huber.Completion.Uniform
public import TauCeti.RingTheory.Perfectoid.RationalLocalization.CharP
import Mathlib.Tactic.Ring

/-!
# Descent of boundedness through a conductor

Let B ⊆ D and write S and R for the corresponding localisations at a common
denominator. We work before separated completion, so the injection S → R
is purely algebraic. Write V for the ring of definition in R. If t is the
conductor element then E = D° + t V is a subring of V. Multiplying elements
of V by the same scalar puts them in E whenever every generating fraction
differs from a bounded constant by a nilpotent modulo t. The nilpotence
degrees can vary, because there are only finitely many generators.
-/

@[expose] public section
namespace LocalPerfectoid.Fibres.Control
noncomputable section

variable {R : Type*} [CommRing R]

/-- A common multiplier for a finite number of generators suffices. -/
theorem bound_closure (E : Subring R) (w : R) (U X : Set R) (hU : U ⊆ E)
    (hX : X.Finite) (hx : ∀ x ∈ X, ∃ n : ℕ, ∀ k : ℕ, w ^ n * x ^ k ∈ E) :
    ∃ n : ℕ, ∀ x ∈ Subring.closure (U ∪ X), w ^ n * x ∈ E := by
  suffices ∃ n : ℕ, ∀ x ∈ Submonoid.closure (U ∪ X), w ^ n * x ∈ E by
    obtain ⟨n,hn⟩ := this
    refine ⟨n,fun x h => ?_⟩
    rw [Subring.mem_closure_iff] at h
    induction h using AddSubgroup.closure_induction with
    | mem _ h => exact hn _ h
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add]; exact E.add_mem a b
    | neg _ _ a => rw [mul_neg]; exact E.neg_mem a
  induction X, hX using Set.Finite.induction_on with
  | empty =>
    refine ⟨0,fun x h => ?_⟩
    rw [Set.union_empty] at h
    rw [pow_zero, one_mul]
    exact (Submonoid.closure_le.mpr (show U ⊆ E.toSubmonoid from hU)) h
  | @insert a s _ _ ih =>
    obtain ⟨n, hn⟩ := ih fun x hx' => hx x (.inr hx')
    obtain ⟨m, hm⟩ := hx a (Set.mem_insert _ _)
    refine ⟨m+n,fun x h => ?_⟩
    rw [Set.union_insert, ← Set.singleton_union, Submonoid.closure_union,
      Submonoid.mem_sup] at h
    obtain ⟨b,hb,y,hy,rfl⟩ := h
    obtain ⟨k,rfl⟩ := Submonoid.mem_closure_singleton.mp hb
    rw [pow_add,mul_mul_mul_comm]
    exact E.mul_mem (hm k) (hn _ hy)

/-- The intermediate ring U + t V. -/
def middle (U V : Subring R) (h : U ≤ V) (t : R) (ht : t ∈ V) : Subring R where
  carrier := {x | ∃ a ∈ U, ∃ b ∈ V, x = a + t*b}
  zero_mem' := ⟨0,U.zero_mem,0,V.zero_mem,by simp⟩
  one_mem' := ⟨1,U.one_mem,0,V.zero_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    exact ⟨_,U.add_mem ha hc,_, V.add_mem hb hd,by ring⟩
  neg_mem' := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact ⟨_,U.neg_mem ha,_,V.neg_mem hb,by ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    exact ⟨_,U.mul_mem ha hc,_, V.add_mem (V.mul_mem (h ha) hd)
      (V.mul_mem hb (V.add_mem (h hc) (V.mul_mem ht hd))),by ring⟩

theorem bound_powers (V E : Subring R) (w t : R)
    (hw : w ∈ E) (ht : ∀ z ∈ V, t*z ∈ E) (hV : ∀ z : R, ∃ n : ℕ, w^n*z ∈ V)
    (x h : R) (hx : x ∈ V) (hh : h ∈ E) (hh' : h ∈ V)
    (hnil : ∃ N : ℕ, t ∣ (x-h)^N)
    (hE : ∀ m : ℕ, ∃ n : ℕ, w^n * (x-h)^m ∈ E) :
    ∃ n : ℕ, ∀ k : ℕ, w^n * x^k ∈ E := by
  obtain ⟨N,z,hz⟩ := hnil
  obtain ⟨l,hl⟩ := hV z
  choose c hc using hE
  obtain ⟨u,hu⟩ := ((Set.finite_Iio N).image c).bddAbove
  let n := max u l
  have hm (m : ℕ) : w^n * (x-h)^m ∈ E := by
    by_cases hm : m < N
    · have hle : c m ≤ n := le_trans (hu (Set.mem_image_of_mem c hm)) (le_max_left _ _)
      rw [← Nat.sub_add_cancel hle,pow_add,mul_assoc]
      exact E.mul_mem (E.pow_mem hw _) (hc m)
    · rw [← Nat.add_sub_of_le (le_of_not_gt hm),pow_add,hz]
      have hle : l ≤ n := le_max_right _ _
      rw [← Nat.sub_add_cancel hle,pow_add,mul_assoc]
      refine E.mul_mem (E.pow_mem hw _) ?_
      rw [show w ^ l * (t * z * (x-h)^(m-N)) =
        t * (w ^ l * z * (x-h)^(m-N)) by ring]
      exact ht _ (V.mul_mem hl (V.pow_mem (V.sub_mem hx hh') _))
  refine ⟨n,fun k => ?_⟩
  suffices ∀ m : ℕ, w^n * (x-h)^m * x^k ∈ E by simpa using this 0
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    intro m
    rw [show w^n * (x-h)^m * x^(k+1) =
      w^n * (x-h)^(m+1) * x^k + h * (w^n * (x-h)^m * x^k) by ring]
    exact E.add_mem (ih _) (E.mul_mem hh (ih _))

end
section Descent

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] (j : S →+* R)
  (B₀ : Subring S) (U V : Subring R) (X : Set S)

/-- The conductor on the coefficient rings extends to the algebraic localisations. -/
theorem conductor_lift (t : S) (hX : X ⊆ B₀)
    (hV : V ≤ Subring.closure ((U : Set R) ∪ j '' X))
    (ht : ∀ a ∈ U, j t * a ∈ B₀.map j) :
    ∀ y ∈ V, j t * y ∈ B₀.map j := by
  intro y hy
  have H := Subring.mem_closure_iff.mp (hV hy)
  clear hy
  induction H using AddSubgroup.closure_induction with
  | zero => simp
  | neg _ _ ih => rw [mul_neg]; exact (B₀.map j).neg_mem ih
  | add _ _ _ _ ih ik => rw [mul_add]; exact (B₀.map j).add_mem ih ik
  | mem a ha =>
    change a ∈ Submonoid.closure ((U : Set R) ∪ j '' X) at ha
    rw [Submonoid.closure_union, Submonoid.mem_sup] at ha
    obtain ⟨b,hb,z,hz,rfl⟩ := ha
    have hb' : b ∈ U := (Submonoid.closure_le.mpr (show (U : Set R) ⊆ U.toSubmonoid
      from Set.Subset.rfl)) hb
    have hz' : z ∈ B₀.map j := by
      refine (Submonoid.closure_le.mpr
        (show j '' X ⊆ (B₀.map j).toSubmonoid from ?_)) hz
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hX hx,rfl⟩
    rw [← mul_assoc]
    exact (B₀.map j).mul_mem (ht b hb') hz'

/-- The intersection of the localised ring of definition V with the smaller
algebraic localisation is bounded by a single multiple of B₀. -/
theorem bound_preimage (t w : S)
    (hU : U ≤ V) (ht : j t ∈ V) (hw : j w ∈ U)
    (hB : ∀ y ∈ B₀, j y ∈ V)
    (hV : V ≤ Subring.closure ((U : Set R) ∪ j '' X))
    (hu : ∀ x : S, j x ∈ U → x ∈ B₀)
    (hcond : ∀ a ∈ U, j t * a ∈ B₀.map j)
    (hclear : ∀ z : R, ∃ n : ℕ, j w ^ n * z ∈ V)
    (hrep : ∀ x : S, ∃ n : ℕ, ∃ a ∈ U, ∃ z ∈ V, j w ^ n * j x = a + j t * z)
    (hX : X ⊆ B₀) (hfin : X.Finite)
    (hnil : ∀ x ∈ X, ∃ a ∈ U, ∃ N : ℕ, j t ∣ (j x - a)^N) :
    ∃ n : ℕ, ∀ x : S, j x ∈ V → w^n*x ∈ B₀ := by
  let E := middle U V hU (j t) ht
  have huE : U ≤ E := fun a ha => ⟨a,ha,0,V.zero_mem,by simp⟩
  have htE : ∀ z ∈ V, j t * z ∈ E := fun z hz => ⟨0,U.zero_mem,z,hz,by simp⟩
  have hpow : ∀ x ∈ j '' X, ∃ n : ℕ, ∀ k : ℕ, j w ^ n * x ^ k ∈ E := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,ha,h⟩ := hnil x hx
    refine bound_powers V E _ _ (huE hw) htE hclear (j x) a (hB _ (hX hx))
      (huE ha) (hU ha) h ?_
    intro m
    obtain ⟨n,hn⟩ := hrep x
    refine ⟨n*m,?_⟩
    rw [pow_mul,← mul_pow,mul_sub]
    exact E.pow_mem (E.sub_mem hn (E.mul_mem (E.pow_mem (huE hw) n) (huE ha))) _
  obtain ⟨n,hn⟩ := bound_closure E _ U (j '' X) huE (hfin.image _) hpow
  refine ⟨n,fun x hx => ?_⟩
  obtain ⟨a,ha,z,hz,h⟩ := hn _ (hV hx)
  obtain ⟨y,hy,he⟩ := conductor_lift j B₀ U V X t hX hV hcond z hz
  have hm : j (w^n*x-y) ∈ U := by
    rw [map_sub,map_mul,map_pow,h,he,add_sub_cancel_right]
    exact ha
  exact (sub_add_cancel (w^n*x) y) ▸ B₀.add_mem (hu _ hm) hy

end Descent
end LocalPerfectoid.Fibres.Control
