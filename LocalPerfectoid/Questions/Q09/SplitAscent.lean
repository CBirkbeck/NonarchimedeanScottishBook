module

public import LocalPerfectoid.Questions.Q09.Descent
public import LocalPerfectoid.Questions.Q32.NilLocalizationLinear
public import TauCeti.RingTheory.Huber.Prod

/-! # Stable uniformity from a finite family of linear projections

On each rational localization, bound the power-bounded set after
multiplication by each of several coefficients adding to one. No
separation, completeness or rank assumption is required.
-/

@[expose] public section
noncomputable section
namespace ScottishNine
open TauCeti TauCeti.Huber TauCeti.Localization Topology Pointwise UniformSpace
open LocalPerfectoid.ScottishBook

variable {A D : Type*} [CommRing A] [CommRing D]
  [TopologicalSpace A] [TopologicalSpace D] [IsTopologicalRing A] [IsTopologicalRing D]
  [IsTateRing A] [IsTateRing D]

theorem scaled_bounded [IsStablyUniform D] (e : A →+* D) (r : D →+ A)
    (hl : ∀ a b, r (e a * b) = a * r b) (he : Continuous e) (hr : Continuous r)
    (P : PairOfDefinition A) (L : Finset A) (t : A)
    (hT : IsOpen (Ideal.span (L : Set A) : Set A)) :
    let S := Localization.Away t
    let hden := P.hasDenominatorPower_of_isOpen_span L t S hT
    letI := P.locUniformSpace L t S hden
    IsBounded ((fun x : S ↦ x * algebraMap A S (r 1)) '' {x | IsPowerBounded x}) := by
  classical
  obtain ⟨Q⟩ := IsHuberRing.nonempty_pairOfDefinition (A := D)
  have hL := IsTateRing.eq_top_of_isOpen hT
  let hden := P.hasDenominatorPower_of_isOpen_span L t (Localization.Away t) hT
  let M := L.image e
  have hM : (M : Set D) = e '' (L : Set A) := Finset.coe_image
  have hMo : IsOpen (Ideal.span (M : Set D) : Set D) := by
    rw [hM, ← Ideal.map_span, hL, Ideal.map_top]
    exact isOpen_univ
  let S := Localization.Away t
  let R := Localization.Away (e t)
  let hD := Q.hasDenominatorPower_of_isOpen_span M (e t) R hMo
  let _ := P.locUniformSpace L t S hden
  have _ := P.isUniformAddGroup_locUniformSpace L t S hden
  have _ := P.isTopologicalRing_locUniformSpace L t S hden
  have _ := P.isHuberRing_locUniformSpace L t S hden
  let _ := Q.locUniformSpace M (e t) R hD
  have _ := Q.isUniformAddGroup_locUniformSpace M (e t) R hD
  have _ := Q.isTopologicalRing_locUniformSpace M (e t) R hD
  have _ := Q.isHuberRing_locUniformSpace M (e t) R hD
  have hRu : IsUniform (Completion R) := IsStablyUniform.isUniform_rationalLocalization Q M
    (e t) hMo
  have : IsUniform R := isUniform_completion_iff.mp hRu
  have hsc : Continuous (algebraMap A S) := by
    rw [P.locUniformSpace_toTopologicalSpace]
    exact P.continuous_algebraMap_locTopology L t S hden
  have : IsTateRing S := IsTateRing.of_continuous hsc
  have hs' : IsUnit (((algebraMap D R).comp e) t) :=
    IsLocalization.Away.algebraMap_isUnit (e t)
  let j : S →+* R := IsLocalization.Away.lift t hs'
  have hj : ∀ a : A, j (algebraMap A S a) = algebraMap D R (e a) :=
    IsLocalization.Away.lift_eq t hs'
  have hjc : Continuous j := by
    rw [P.locUniformSpace_toTopologicalSpace]
    refine P.continuous_of_continuous_algebraMap_of_isPowerBounded L t S hden j ?_ ?_
    · have hd : Continuous (algebraMap D R) := by
        rw [Q.locUniformSpace_toTopologicalSpace]
        exact Q.continuous_algebraMap_locTopology M (e t) R hD
      exact (hd.comp he).congr (fun a ↦ (hj a).symm)
    · intro f hf
      rw [Summand.map_divBy e t j hj]
      exact Q.isPowerBounded_divBy_locUniformSpace M _ R hD (by rw [hM]; exact ⟨f, hf, rfl⟩)
  obtain ⟨w, hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨l, lc, ll, n, hn⟩ := SplitNil.bounded_coords e r hl t j hj he hr P Q L M hM w hw
  have ho : IsOpen (Q.locSubring M (e t) R : Set R) := by
    rw [Q.locUniformSpace_toTopologicalSpace]
    exact Q.isOpen_locSubring _ _ _ hD
  have hb : IsBounded (P.locSubring L t S : Set S) := by
    rw [P.locUniformSpace_toTopologicalSpace]
    exact P.isBounded_locSubring _ _ _ hden
  have hu := hw.map hsc
  obtain ⟨m, hm⟩ := (IsUniform.isBounded_setOf_isPowerBounded (A := R)).exists_pow_mul_subset
    (hu.map hjc).isTopologicallyNilpotent (ho.mem_nhds (Subring.zero_mem _))
  have hunit := hu.isUnit.pow (n + m)
  refine ((isBounded_singleton (↑hunit.unit⁻¹ : S)).mul hb).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have hm' : j (algebraMap A S w ^ m) * j x ∈ Q.locSubring M (e t) R := by
    rw [map_pow]
    exact hm (Set.mul_mem_mul (Set.mem_singleton _)
      ((show IsPowerBounded x from hx).map_of_isTateRing hjc.continuousAt))
  have hl₁ : l 1 = algebraMap A S (r 1) := by simpa only [map_one] using lc 1
  have hlx : l (j x) = x * algebraMap A S (r 1) := by simpa only [mul_one, hl₁] using ll x 1
  have hz := hn _ hm'
  rw [ll, hlx, ← mul_assoc, ← pow_add] at hz
  exact ⟨_, Set.mem_singleton _, _, hz, by simp only [← mul_assoc, hunit.val_inv_mul, one_mul]; rfl⟩

variable {ι : Type*} [Fintype ι] {B : ι → Type*}
  [∀ i, CommRing (B i)] [∀ i, TopologicalSpace (B i)] [∀ i, IsTopologicalRing (B i)]
  [∀ i, IsTateRing (B i)] [∀ i, IsStablyUniform (B i)]

/-- Joint linear splitting suffices. The rings and the rational charts
used to obtain the bounds may vary with the index. -/
theorem stablyUniform_of_family
    (e : ∀ i, A →+* B i) (r : ∀ i, B i →+ A)
    (hl : ∀ i a b, r i (e i a * b) = a * r i b)
    (he : ∀ i, Continuous (e i)) (hr : ∀ i, Continuous (r i))
    (h1 : ∑ i, r i 1 = 1) : IsStablyUniform A where
  isUniform_rationalLocalization P L t hT := by
    classical
    let S := Localization.Away t
    let hden := P.hasDenominatorPower_of_isOpen_span L t S hT
    let _ := P.locUniformSpace L t S hden
    have _ := P.isUniformAddGroup_locUniformSpace L t S hden
    have _ := P.isTopologicalRing_locUniformSpace L t S hden
    have _ := P.isHuberRing_locUniformSpace L t S hden
    apply isUniform_completion_iff.mpr
    apply isUniform_iff.mpr
    let U := {x : S | IsPowerBounded x}
    have hb (s : Finset ι) :
        IsBounded ((fun x : S ↦ x * algebraMap A S (∑ i ∈ s, r i 1)) '' U) := by
      induction s using Finset.induction_on with
      | empty =>
        apply (isBounded_singleton (0 : S)).subset
        rintro _ ⟨x, hx, rfl⟩
        simp
      | @insert i s hi ih =>
        have h := scaled_bounded (e i) (r i) (hl i) (he i) (hr i) P L t hT
        refine (h.add ih).subset ?_
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, by
          simp only [Finset.sum_insert hi, map_add, mul_add]; rfl⟩
    simpa [h1, U] using hb Finset.univ

/-- Any Tate ring topologically isomorphic to a finite product of stably
uniform Tate rings is stably uniform. -/
theorem stablyUniform_of_product (φ : A ≃+* (∀ i, B i))
    (hc : Continuous φ) (hi : Continuous φ.symm) : IsStablyUniform A := by
  classical
  let e (i : ι) : A →+* B i := (Pi.evalRingHom B i).comp φ.toRingHom
  let r (i : ι) : B i →+ A :=
    { toFun := fun b ↦ φ.symm (Pi.single i b)
      map_zero' := by simp
      map_add' := by intro x y; simp [Pi.single_add] }
  have eq (i : ι) (b : B i) : φ (r i b) = Pi.single i b := φ.apply_symm_apply _
  refine stablyUniform_of_family e r ?_ (fun i ↦ (continuous_apply i).comp hc) ?_ ?_
  · intro i a b
    apply φ.injective
    rw [map_mul φ, eq, eq]
    funext j
    by_cases h : j = i
    · subst j; simp [e]
    · simp [Pi.single_eq_of_ne h]
  · intro i
    apply hi.comp (f := fun b : B i ↦ Pi.single i b)
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j; simp only [Pi.single_eq_same]; exact continuous_id
    · simp [Pi.single_eq_of_ne h, continuous_const]
  · apply φ.injective
    rw [map_sum, map_one]
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [eq]
    · intro i _ h
      simp [eq, Pi.single_eq_of_ne (Ne.symm h)]
    · simp

/-- In particular no new obstruction occurs on globally split covers. -/
theorem problem9_split [IsStablyUniform D] (φ : A ≃+* (ι → D))
    (hc : Continuous φ) (hi : Continuous φ.symm) :
    IsStablyUniform A :=
  stablyUniform_of_product (B := fun _ : ι ↦ D) φ hc hi

end ScottishNine
end
