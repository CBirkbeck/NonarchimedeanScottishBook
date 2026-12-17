module

public import LocalPerfectoid.Questions.Q09.AdicDescent

/-! # A projection estimate with extra numerators

An extra numerator may consume several powers of a defining ideal.
The estimate is preserved by products, so it applies on intersections.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree

open TauCeti TauCeti.Huber TauCeti.Localization Topology Pointwise UniformSpace
open LocalPerfectoid.ScottishBook

variable {A C : Type*} [CommRing A] [CommRing C]
    [TopologicalSpace A] [TopologicalSpace C]
    (P : PairOfDefinition A) (Q : PairOfDefinition C) (e : A →+* C)

/-- Each numerator upstairs is a small coefficient times the image of a
numerator allowed after multiplication by a matching ideal power. -/
def Controlled (T : Set A) (M : Set C) : Prop :=
  ∀ y ∈ M, ∃ (k : ℕ) (a : A) (c : C), y = c * e a ∧ c ∈ Q.idealImage k ∧
    ∀ d ∈ P.idealImage k, d * a ∈ Ideal.span T

theorem Controlled.mul {T U : Set A} {M N : Set C} (h : Controlled P Q e T M)
    (g : Controlled P Q e U N) : Controlled P Q e (T * U) (M * N) := by
  rintro _ ⟨y, hy, z, hz, rfl⟩
  obtain ⟨k, a, c, rfl, hc, ha⟩ := h y hy
  obtain ⟨l, b, d, rfl, hd, hb⟩ := g z hz
  refine ⟨k + l, a * b, c * d, by
    rw [map_mul, mul_mul_mul_comm], Q.mul_mem_idealImage_add hc hd, ?_⟩
  intro u hu
  obtain ⟨v, hv, rfl⟩ := (P.mem_idealImage _).mp hu
  rw [pow_add] at hv
  rw [← Ideal.span_mul_span]
  refine Submodule.mul_induction_on hv ?_ ?_
  case refine_1 =>
    intro r hr s hs
    rw [Subring.coe_mul, mul_mul_mul_comm]
    exact Ideal.mul_mem_mul (ha _ ((P.mem_idealImage _).mpr ⟨r, hr, rfl⟩))
      (hb _ ((P.mem_idealImage _).mpr ⟨s, hs, rfl⟩))
  case refine_2 =>
    intro x y hx hy
    rw [Subring.coe_add, add_mul]
    exact Ideal.add_mem _ hx hy

variable (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]

theorem div_mem_span (hP : P.ringOfDefinition = ⊤) (a : A) (ha : a ∈ Ideal.span T) :
    (divBy a s : S) ∈ P.locSubring T s S := by
  induction ha using Submodule.span_induction with
  | mem x hx => exact P.divBy_mem_locSubring T s S hx
  | zero => rw [divBy_zero]; exact Subring.zero_mem _
  | add x y _ _ hx hy => rw [divBy_add]; exact Subring.add_mem _ hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, divBy_mul]
    exact Subring.mul_mem _ (P.algebraMap_mem_locSubring T s S (by rw [hP]; trivial)) hx

theorem consume (hP : P.ringOfDefinition = ⊤) {a : A} {k : ℕ}
    (ha : ∀ d ∈ P.idealImage k, d * a ∈ Ideal.span T)
    {x : S} {m : ℕ} (hx : x ∈ P.locIdealImage T s S (m + k)) :
    divBy a s * x ∈ P.locIdealImage T s S m := by
  obtain ⟨d, hd, rfl⟩ := (P.mem_locIdealImage_iff T s S _).mp hx
  clear hx
  rw [pow_add] at hd
  refine Submodule.mul_induction_on hd ?_ ?_
  case refine_2 =>
    intro x y hx hy
    rw [Subring.coe_add, mul_add]
    exact AddSubgroup.add_mem _ hx hy
  case refine_1 =>
    intro u hu v hv
    rw [Subring.coe_mul, mul_left_comm]
    apply P.locIdealImage_mul_locSubring_subset T s S m
    apply Set.mul_mem_mul ((P.mem_locIdealImage_iff T s S m).mpr ⟨u, hu, rfl⟩)
    rw [P.locIdeal_pow_eq_span] at hv
    induction hv using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Subring.coe_add, mul_add]
      exact Subring.add_mem _ hx hy
    | smul z x _ hx =>
      rw [smul_eq_mul, Subring.coe_mul, mul_left_comm]
      exact Subring.mul_mem _ z.property hx
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      rw [P.toLocSubring_apply, mul_comm, ← divBy_mul]
      exact div_mem_span P T s S hP _ (ha _ ((P.mem_idealImage _).mpr ⟨b, hb, rfl⟩))

variable {S} {R : Type*} [CommRing R] [Algebra C R] [IsLocalization.Away (e s) R]
    (M : Set C) (r : C →+ A) (j : S →+* R)
    (hj : ∀ a, j (algebraMap A S a) = algebraMap C R (e a))
    (l : R →+ S) (lc : ∀ b, l (algebraMap C R b) = algebraMap A S (r b))
    (ll : ∀ x y, l (j x * y) = x * l y)
    (hP : P.ringOfDefinition = ⊤) (hM : Controlled P Q e T M)
    {B : ℕ} (hr : ∀ n b, b ∈ Q.idealImage (n + B) → r b ∈ P.idealImage n)

include hj lc ll hP hM hr in
private theorem term {x : R} (hx : x ∈ Q.locSubring M (e s) R) :
    ∀ n b, b ∈ Q.idealImage (n + B) →
      l (algebraMap C R b * x) ∈ P.locIdealImage T s S n := by
  let U := Set.range (fun f : M ↦ (divBy (f : C) (e s) : R))
  have hy : x ∈ Submodule.span Q.ringOfDefinition (Submonoid.closure U : Set R) := by
    rw [← Algebra.adjoin_eq_span]
    rwa [Q.locSubring_eq_adjoin] at hx
  clear hx
  induction hy using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    intro n b hb
    rw [mul_add, map_add]
    exact AddSubgroup.add_mem _ (hx n b hb) (hy n b hb)
  | smul a x _ hx =>
    intro n b hb
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply Q.ringOfDefinition C R,
      Algebra.algebraMap_ofSubsemiring_apply, ← mul_assoc, ← map_mul]
    exact hx n _ (by rw [mul_comm]; exact Q.mul_mem_idealImage a.property hb)
  | mem μ hμ =>
    change μ ∈ Submonoid.closure U at hμ
    induction hμ using Submonoid.closure_induction_left with
    | one =>
      intro n b hb
      rw [mul_one, lc]
      obtain ⟨z, hz, hz'⟩ := (P.mem_idealImage n).mp (hr n b hb)
      rw [← hz']
      exact P.algebraMap_mem_locIdealImage T s S hz
    | mul_left x hx y _ ih =>
      obtain ⟨⟨d, hd⟩, rfl⟩ := hx
      obtain ⟨k, a, c, rfl, hc, ha⟩ := hM d hd
      intro n b hb
      change l (algebraMap C R b * (divBy (c * e a) (e s) * y)) ∈ _
      rw [divBy_mul, ← Summand.map_divBy e s j hj,
        show ∀ v w z : R, v * (w * z * y) = z * (v * w * y) from by intros; ring,
        ll, ← map_mul]
      apply consume P T s S hP ha
      exact ih (n + k) _ (by rw [Nat.add_right_comm n k B]; exact Q.mul_mem_idealImage_add hb hc)

include hj lc ll hP hM hr in
theorem filtration {m : ℕ}
    {x : R} (hx : x ∈ Q.locIdealImage M (e s) R (m + B)) :
    l x ∈ P.locIdealImage T s S m := by
  obtain ⟨d, hd, rfl⟩ := (Q.mem_locIdealImage_iff M (e s) R (m + B)).mp hx
  clear hx
  rw [Q.locIdeal_pow_eq_span] at hd
  suffices ∀ w : Q.locSubring M (e s) R, l ((d : R) * (w : R)) ∈ P.locIdealImage T s S m by
    simpa using this 1
  induction hd using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    intro w
    rw [Subring.coe_add, add_mul, map_add]
    exact AddSubgroup.add_mem _ (hx _) (hy _)
  | smul a x _ hx =>
    intro w
    rw [smul_eq_mul, Subring.coe_mul, mul_comm (a : R), mul_assoc]
    exact hx (a * w)
  | mem μ hμ =>
    intro w
    obtain ⟨b, hb, rfl⟩ := hμ
    rw [Q.toLocSubring_apply]
    exact term P Q e T s M r j hj l lc ll hP hM hr w.property m _
      ((Q.mem_idealImage (m + B)).mpr ⟨b, hb, rfl⟩)

variable [IsTopologicalRing A] [IsTopologicalRing C]

include hj lc ll hP hM hr in
theorem continuous_localized
    (hT : P.HasDenominatorPower T s S) (hD : Q.HasDenominatorPower M (e s) R) :
    letI := P.locTopology T s S hT
    letI := Q.locTopology M (e s) R hD
    Continuous l := by
  let _ := P.locTopology T s S hT
  let _ := Q.locTopology M (e s) R hD
  have _ := P.isTopologicalRing_locTopology T s S hT
  have _ := Q.isTopologicalRing_locTopology M (e s) R hD
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  apply ((Q.hasBasis_nhds_zero_locTopology M (e s) R hD).tendsto_iff
    (P.hasBasis_nhds_zero_locTopology T s S hT)).mpr
  intro m _
  exact ⟨m + B, trivial, fun _ hx ↦ filtration P Q e T s M r j hj l lc ll hP hM hr hx⟩

end ScottishThirtyThree
end
