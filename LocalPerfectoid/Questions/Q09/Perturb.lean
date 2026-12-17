module

public import TauCeti.RingTheory.Huber.ResidueField
public import TauCeti.RingTheory.Huber.RingOfDefinition
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Simultaneous primitive perturbations in finite étale fibres -/

@[expose] public section
noncomputable section

namespace ScottishNine.Perturb

open Polynomial Algebra TensorProduct Filter Module

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B] [Module.Finite k B]

/-- A nonunit vanishes at a geometric point, even without étaleness. -/
theorem isUnit_of_points {x : B}
    (h : ∀ σ : B →ₐ[k] AlgebraicClosure k, σ x ≠ 0) : IsUnit x := by
  by_contra hx
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {x})
    (mt Ideal.span_singleton_eq_top.mp hx)
  let φ : B ⧸ m →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  apply h (φ.comp (Ideal.Quotient.mkₐ k m))
  have hz : (Ideal.Quotient.mkₐ k m) x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (Set.mem_singleton x)))
  rw [AlgHom.comp_apply, hz, map_zero]

section Etale

variable [Etale k B]

/-- Étale fibres over the algebraic closure have exactly the expected
number of points, including the rank-zero case. -/
theorem card_points (k B : Type*) [Field k] [CommRing B] [Algebra k B]
    [Module.Finite k B] [Etale k B] :
    Nat.card (B →ₐ[k] AlgebraicClosure k) = finrank k B := by
  classical
  let K := AlgebraicClosure k
  let C := K ⊗[k] B
  let e : C ≃ₐ[K] PrimeSpectrum C → K := FormallyEtale.equivPiOfIsSepClosed K C
  let f (i : PrimeSpectrum C) : C →ₐ[K] K := (Pi.evalAlgHom K (fun _ ↦ K) i).comp e.toAlgHom
  let g (i : PrimeSpectrum C) : B →ₐ[k] K :=
    ((f i).restrictScalars k).comp Algebra.TensorProduct.includeRight
  have hg : Function.Injective g := by
    intro i j hij
    have h : f i = f j := Algebra.TensorProduct.ext (Subsingleton.elim _ _) hij
    let v : PrimeSpectrum C → K := fun p ↦ if p = i then 1 else 0
    have hv : e (e.symm v) i = e (e.symm v) j := DFunLike.congr_fun h _
    rw [e.apply_symm_apply] at hv
    by_contra hne
    simp [v, Ne.symm hne] at hv
  have : IsArtinianRing C := isArtinian_of_tower K inferInstance
  let _ := Fintype.ofFinite (PrimeSpectrum C)
  have he := e.toLinearEquiv.finrank_eq
  change finrank K (K ⊗[k] B) = finrank K (PrimeSpectrum C → K) at he
  rw [finrank_baseChange, finrank_pi, ← Nat.card_eq_fintype_card] at he
  exact le_antisymm (card_algHom_le_finrank _ _ _)
    (he.le.trans (Nat.card_le_card_of_injective g hg))

/-- Separating the geometric points implies generation over the base
field. No assumption of connectedness is needed. -/
theorem primitive {x : B} (h : Function.Injective (fun σ : B →ₐ[k] AlgebraicClosure k ↦ σ x)) :
    Algebra.adjoin k ({x} : Set B) = ⊤ := by
  let C := Algebra.adjoin k ({x} : Set B)
  let f (σ : B →ₐ[k] AlgebraicClosure k) := σ.comp C.val
  have hf : Function.Injective f := by
    intro σ τ he
    exact h (DFunLike.congr_fun he (⟨x, Algebra.self_mem_adjoin_singleton k x⟩ : C))
  have he : finrank k B ≤ finrank k C := by
    rw [← card_points k B]
    exact (Nat.card_le_card_of_injective f hf).trans (card_algHom_le_finrank _ _ _)
  have ht := Submodule.eq_top_of_finrank_eq (S := C.toSubmodule)
    (le_antisymm (Submodule.finrank_le _) he)
  exact SetLike.ext fun y ↦ show y ∈ C.toSubmodule ↔ y ∈ (⊤ : Submodule k B) by rw [ht]

/-- The characteristic polynomial is separable at a separating element. -/
theorem separable_charpoly {x : B}
    (h : Function.Injective (fun σ : B →ₐ[k] AlgebraicClosure k ↦ σ x)) :
    (lmul k B x).charpoly.Separable := by
  let F := (lmul k B x).charpoly
  have hF : F ≠ 0 := (LinearMap.charpoly_monic _).ne_zero
  let f (σ : B →ₐ[k] AlgebraicClosure k) : F.rootSet (AlgebraicClosure k) :=
    ⟨σ x, (mem_rootSet_of_ne hF).mpr (by
      rw [aeval_algHom_apply, Algebra.aeval_self_charpoly_lmul, map_zero])⟩
  have hf : Function.Injective f := fun _ _ he ↦ h (congrArg Subtype.val he)
  apply (card_rootSet_eq_natDegree_iff_of_splits (K := AlgebraicClosure k)
    hF (IsAlgClosed.splits _)).mp
  rw [← Nat.card_eq_fintype_card]
  refine le_antisymm (F.ncard_rootSet_le _) ?_
  rw [show F.natDegree = finrank k B from LinearMap.charpoly_natDegree _, ← card_points k B]
  exact Nat.card_le_card_of_injective f hf

theorem derivative_unit {x : B}
    (h : Function.Injective (fun σ : B →ₐ[k] AlgebraicClosure k ↦ σ x)) :
    IsUnit (aeval x (lmul k B x).charpoly.derivative) := by
  have hc : IsCoprime (lmul k B x).charpoly (lmul k B x).charpoly.derivative :=
    separable_charpoly h
  have hv := hc.map (aeval x).toRingHom
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Algebra.aeval_self_charpoly_lmul,
    isCoprime_zero_left] at hv
  exact hv

end Etale

/-- Each nonconstant affine equation forbids at most one exponent. -/
theorem avoid {K : Type*} [Field K] {s : ℕ → K} (hs : Function.Injective s)
    {x y a b : K} (h : x ≠ y ∨ a ≠ b) :
    ∀ᶠ n in atTop, x + s n * a ≠ y + s n * b := by
  by_cases e : a = b
  · subst a
    exact Eventually.of_forall fun _ he ↦ (h.resolve_right (by simp)) (add_right_cancel he)
  by_cases hex : ∃ n, x + s n * a = y + s n * b
  · obtain ⟨m, hm⟩ := hex
    filter_upwards [eventually_ne_atTop m] with n hn he
    apply hn
    apply hs
    apply mul_right_cancel₀ (sub_ne_zero.mpr e)
    linear_combination he - hm
  exact Eventually.of_forall fun n he ↦ hex ⟨n, he⟩

variable {π : k}

private theorem inj_pow (hπ : Function.Injective (fun n : ℕ ↦ π ^ n)) :
    Function.Injective (fun n : ℕ ↦ algebraMap k (AlgebraicClosure k) (π ^ n)) :=
  (algebraMap k (AlgebraicClosure k)).injective.comp hπ

/-- A sufficiently high perturbation preserves all separations made by
either summand. -/
theorem eventually_pairs (hπ : Function.Injective (fun n : ℕ ↦ π ^ n)) (x a : B) :
    ∀ᶠ n : ℕ in atTop, ∀ σ τ : B →ₐ[k] AlgebraicClosure k,
      σ x ≠ τ x ∨ σ a ≠ τ a →
      σ (x + algebraMap k B (π ^ n) * a) ≠ τ (x + algebraMap k B (π ^ n) * a) := by
  refine eventually_all.mpr fun σ ↦ eventually_all.mpr fun τ ↦ ?_
  by_cases h : σ x ≠ τ x ∨ σ a ≠ τ a
  · filter_upwards [avoid (inj_pow hπ) h] with n hn _
    simpa only [map_add, map_mul, AlgHom.commutes] using hn
  exact Eventually.of_forall fun _ he ↦ (h he).elim

/-- Point separation can be obtained directly in a generating source
ring, using only addition and multiplication by powers of the given
scalar. This avoids clearing a denominator in the support field. -/
theorem exists_separating_map {A : Type*} [CommRing A] (ρ : A →+* B)
    (hgen : ∀ σ τ : B →ₐ[k] AlgebraicClosure k, (∀ x, σ (ρ x) = τ (ρ x)) → σ = τ)
    (t : A) (ht : ρ t = algebraMap k B π) (hπ : Function.Injective (fun n : ℕ ↦ π ^ n)) :
    ∃ a : A, Function.Injective (fun σ : B →ₐ[k] AlgebraicClosure k ↦ σ (ρ a)) := by
  classical
  let H := B →ₐ[k] AlgebraicClosure k
  let _ := Fintype.ofFinite H
  suffices ∀ s : Finset (H × H), ∃ x : A, ∀ σ τ : H, (σ, τ) ∈ s → σ (ρ x) = τ (ρ x) → σ = τ by
    obtain ⟨x, hx⟩ := this Finset.univ
    exact ⟨x, fun {σ τ} ↦ hx σ τ (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p s _ ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨σ, τ⟩ := p
    by_cases h : σ = τ
    · refine ⟨x, fun α β hp he ↦ ?_⟩
      rcases Finset.mem_insert.mp hp with heq | hmem
      · exact (Prod.mk.inj heq).1.trans (h.trans (Prod.mk.inj heq).2.symm)
      exact hx α β hmem he
    obtain ⟨y, hy⟩ := not_forall.mp (mt (hgen σ τ) h)
    obtain ⟨n, hn⟩ := (eventually_pairs hπ (ρ x) (ρ y)).exists
    refine ⟨x + t ^ n * y, fun α β hp he ↦ ?_⟩
    rw [map_add, map_mul, map_pow, ht, ← map_pow] at he
    by_contra hne
    apply hn α β _ he
    rcases Finset.mem_insert.mp hp with heq | hmem
    · rw [(Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
      exact Or.inr hy
    exact Or.inl (mt (hx α β hmem) hne)

theorem exists_separating (hπ : Function.Injective (fun n : ℕ ↦ π ^ n)) :
    ∃ a : B, Function.Injective (fun σ : B →ₐ[k] AlgebraicClosure k ↦ σ a) :=
  exists_separating_map (RingHom.id B) (fun _ _ h ↦ AlgHom.ext h) _ rfl hπ

/-- The same exponent works for all members of a finite family. -/
theorem eventually_separates (hπ : Function.Injective (fun n : ℕ ↦ π ^ n))
    {a : B} (ha : Function.Injective (fun σ : B →ₐ[k] AlgebraicClosure k ↦ σ a)) (x : B) :
    ∀ᶠ n : ℕ in atTop,
      Function.Injective (fun σ : B →ₐ[k] AlgebraicClosure k ↦
      σ (x + algebraMap k B (π ^ n) * a)) := by
  filter_upwards [eventually_pairs hπ x a] with n hn σ τ he
  by_contra h
  exact hn σ τ (Or.inr (mt (@ha σ τ) h)) he

/-- A sufficiently high scalar translate avoids the zero section. -/
theorem eventually_unit (hπ : Function.Injective (fun n : ℕ ↦ π ^ n)) (x : B) :
    ∀ᶠ n : ℕ in atTop, IsUnit (x + algebraMap k B (π ^ n)) := by
  suffices ∀ᶠ n : ℕ in atTop, ∀ σ : B →ₐ[k] AlgebraicClosure k,
      σ (x + algebraMap k B (π ^ n)) ≠ 0 from this.mono fun _ ↦ isUnit_of_points
  refine eventually_all.mpr fun σ ↦ ?_
  filter_upwards [avoid (inj_pow hπ) (x := σ x) (y := 0) (Or.inr one_ne_zero)] with n hn
  simpa using hn

/-- Perturbing the denominator first separates its values and then
makes the entire tuple of values nonzero. Both powers can be taken
arbitrarily high, independently of any topology on the field. -/
theorem eventually_denominator (hπ : Function.Injective (fun n : ℕ ↦ π ^ n))
    {a : B} (ha : Function.Injective (fun σ : B →ₐ[k] AlgebraicClosure k ↦ σ a))
    {q : k} (hq : q ≠ 0) (g : B) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ l : ℕ in atTop,
      let d := g + algebraMap k B q * (algebraMap k B (π ^ n) * a + algebraMap k B (π ^ l))
      IsUnit d ∧ Function.Injective (fun σ : B →ₐ[k] AlgebraicClosure k ↦ σ d) := by
  let z := algebraMap k B q⁻¹ * g
  have hq' : algebraMap k (AlgebraicClosure k) q ≠ 0 := (_root_.map_ne_zero _).mpr hq
  filter_upwards [eventually_separates hπ ha z] with n hn
  let x := z + algebraMap k B (π ^ n) * a
  filter_upwards [eventually_unit hπ x] with l hl
  have hd : g + algebraMap k B q * (algebraMap k B (π ^ n) * a + algebraMap k B (π ^ l)) =
      algebraMap k B q * (x + algebraMap k B (π ^ l)) := by
    unfold x z
    conv_rhs =>
      rw [add_assoc, mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hq, map_one, one_mul]
  rw [hd]
  refine ⟨((isUnit_iff_ne_zero.mpr hq).map _).mul hl, ?_⟩
  intro σ τ he
  change σ (_ * (x + algebraMap k B (π ^ l))) = τ (_ * (x + algebraMap k B (π ^ l))) at he
  rw [map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, map_add σ x, map_add τ x,
    AlgHom.commutes, AlgHom.commutes] at he
  exact hn (add_right_cancel (mul_left_cancel₀ hq' he))

omit [Module.Finite k B] in
theorem separates_inverse {q : k} (hq : q ≠ 0) {d : Bˣ}
    (hd : Function.Injective (fun σ : B →ₐ[k] AlgebraicClosure k ↦ σ d)) :
    Function.Injective (fun σ : B →ₐ[k] AlgebraicClosure k ↦ σ (algebraMap k B q * ↑d⁻¹)) := by
  intro σ τ he
  change σ (algebraMap k B q * ↑d⁻¹) = τ (algebraMap k B q * ↑d⁻¹) at he
  rw [map_mul, map_mul, AlgHom.commutes, AlgHom.commutes] at he
  have hh := mul_left_cancel₀ ((_root_.map_ne_zero (algebraMap k (AlgebraicClosure k))).mpr hq) he
  apply hd
  apply mul_right_cancel₀ (d⁻¹.isUnit.map σ).ne_zero
  rw [← map_mul, hh, ← map_mul, Units.mul_inv, map_one, map_one]

/-- A single translation exponent suffices for a finite tuple. -/
theorem eventually_fractions (hπ : Function.Injective (fun n : ℕ ↦ π ^ n))
    {a : B} (ha : Function.Injective (fun σ : B →ₐ[k] AlgebraicClosure k ↦ σ a))
    {ι : Type*} [Finite ι] (f : ι → B) (d : Bˣ) :
    ∀ᶠ m : ℕ in atTop, ∀ i : ι, Function.Injective (fun σ : B →ₐ[k] AlgebraicClosure k ↦
      σ (f i * ↑d⁻¹ + algebraMap k B (π ^ m) * a)) :=
  eventually_all.mpr fun _ ↦ eventually_separates hπ ha _

/-- All the primitive choices in the fibre, with any prescribed lower
bound on the perturbation exponents. -/
theorem perturb [Etale k B] (hπ : Function.Injective (fun n : ℕ ↦ π ^ n))
    {q : k} (hq : q ≠ 0) (g : B) {ι : Type*} [Finite ι] (f : ι → B) (N : ℕ) :
    ∃ a : B, Algebra.adjoin k ({a} : Set B) = ⊤ ∧
      ∃ n ≥ N, ∃ l ≥ N, ∃ m ≥ N, ∃ d : Bˣ,
      (d : B) = g + algebraMap k B q * (algebraMap k B (π ^ n) * a + algebraMap k B (π ^ l)) ∧
      Function.Injective (fun σ : B →ₐ[k] AlgebraicClosure k ↦ σ d) ∧
      Function.Injective (fun σ : B →ₐ[k] AlgebraicClosure k ↦ σ (algebraMap k B q * ↑d⁻¹)) ∧
      ∀ i : ι, Function.Injective (fun σ : B →ₐ[k] AlgebraicClosure k ↦
        σ (f i * ↑d⁻¹ + algebraMap k B (π ^ m) * a)) := by
  obtain ⟨a, ha⟩ := exists_separating (B := B) hπ
  obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop N).and (eventually_denominator hπ ha hq g)).exists
  obtain ⟨l, hl, hd, hd'⟩ := ((eventually_ge_atTop N).and hn').exists
  obtain ⟨m, hm, hm'⟩ := ((eventually_ge_atTop N).and (eventually_fractions hπ ha f hd.unit)).exists
  exact ⟨a, primitive ha, n, hn, l, hl, m, hm, hd.unit, rfl, hd', separates_inverse hq
    (d := hd.unit) hd', hm'⟩

section Fibre

open TauCeti.Huber Topology

variable {A D : Type*} [CommRing A] [CommRing D] [Algebra A D] [Module.Finite A D]
  (k : Type*) [Field k] [Algebra A k]

/-- The separating element can be chosen in the original algebra before
base change to the field. -/
theorem exists_separating_tensor (t : A)
    (ht : Function.Injective (fun n : ℕ ↦ algebraMap A k (t ^ n))) :
    ∃ a : D, Function.Injective
      (fun σ : k ⊗[A] D →ₐ[k] AlgebraicClosure k ↦ σ (1 ⊗ₜ[A] a)) := by
  let ρ : D →ₐ[A] k ⊗[A] D := Algebra.TensorProduct.includeRight
  have ht' : Function.Injective (fun n : ℕ ↦ (algebraMap A k t) ^ n) := by
    simpa only [map_pow] using ht
  refine exists_separating_map ρ.toRingHom ?_ (algebraMap A D t) ?_ ht'
  · intro σ τ h
    exact Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext h)
  · exact (ρ.commutes t).trans (IsScalarTower.algebraMap_apply A k (k ⊗[A] D) t)

variable [Etale A D] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A]
    [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D]

/-- For an arbitrary point of a complete Tate base, the finitely many
perturbations may be made by actual elements of the original algebra.
The denominator correction and the common translation are topologically
nilpotent there. In the fibre the perturbed denominator is a unit and
all the required characteristic polynomials have unit derivative. -/
theorem fibre (hc : Continuous (algebraMap A D)) {t q : A} (ht : IsPseudoUniformizer t)
    (hq : IsUnit q) (g : D) {ι : Type*} [Finite ι] (f : ι → D) (N : ℕ) :
    let C := k ⊗[A] D
    let ρ : D →ₐ[A] C := Algebra.TensorProduct.includeRight
    ∃ a : D, Algebra.adjoin k ({ρ a} : Set C) = ⊤ ∧
      ∃ n ≥ N, ∃ l ≥ N, ∃ m ≥ N,
      let δ := (algebraMap A D t) ^ n * a + (algebraMap A D t) ^ l
      let u := (algebraMap A D t) ^ m * a
      IsTopologicallyNilpotent δ ∧ IsTopologicallyNilpotent u ∧
      ∃ d : Cˣ, (d : C) = ρ (g + algebraMap A D q * δ) ∧
        Function.Injective (fun σ : C →ₐ[k] AlgebraicClosure k ↦ σ d) ∧
        (∀ i : ι, Function.Injective (fun σ : C →ₐ[k] AlgebraicClosure k ↦
          σ (ρ (f i) * ↑d⁻¹ + ρ u))) ∧
        IsUnit (aeval (d : C) (lmul k C (d : C)).charpoly.derivative) ∧
        (let b := algebraMap k C (algebraMap A k q) * ↑d⁻¹
         IsUnit (aeval b (lmul k C b).charpoly.derivative)) ∧
        ∀ i : ι, let b := ρ (f i) * ↑d⁻¹ + ρ u
                 IsUnit (aeval b (lmul k C b).charpoly.derivative) := by
  intro C ρ
  have hπ := ht.injective_map_pow (algebraMap A k)
  obtain ⟨a, ha⟩ := exists_separating_tensor (D := D) k t hπ
  simp only [map_pow] at hπ
  have hq' := (hq.map (algebraMap A k)).ne_zero
  have ht' : Tendsto (fun n : ℕ ↦ (algebraMap A D t) ^ n) atTop (𝓝 0) :=
    (ht.map hc).isTopologicallyNilpotent
  have ha' : ∀ᶠ n : ℕ in atTop, IsTopologicallyNilpotent ((algebraMap A D t) ^ n * a) := by
    have h := ht'.mul_const a
    rw [zero_mul] at h
    exact h.eventually
      (isOpen_setOf_isTopologicallyNilpotent.mem_nhds IsTopologicallyNilpotent.zero)
  obtain ⟨n, ⟨hn, hn₀⟩, hn'⟩ := (((eventually_ge_atTop N).and ha').and
    (eventually_denominator hπ ha hq' (ρ g))).exists
  obtain ⟨l, ⟨hl, hl₀⟩, hd, hd'⟩ :=
    (((eventually_ge_atTop N).and (eventually_gt_atTop 0)).and hn').exists
  let d := hd.unit
  obtain ⟨m, ⟨hm, hm₀⟩, hm'⟩ := (((eventually_ge_atTop N).and ha').and
    (eventually_fractions hπ ha (fun i ↦ ρ (f i)) d)).exists
  have hρ (x : A) : ρ (algebraMap A D x) = algebraMap k C (algebraMap A k x) :=
    (ρ.commutes x).trans (IsScalarTower.algebraMap_apply A k C x)
  have hs (i : ι) : Function.Injective (fun σ : C →ₐ[k] AlgebraicClosure k ↦
      σ (ρ (f i) * ↑d⁻¹ + ρ ((algebraMap A D t) ^ m * a))) := by
    simp only [map_mul, map_pow, hρ]
    simpa only [map_pow, ρ, C, Algebra.TensorProduct.includeRight_apply] using hm' i
  refine ⟨a, primitive ha, n, hn, l, hl, m, hm, isTopologicallyNilpotent_add hn₀
    ((ht.map hc).isTopologicallyNilpotent.pow hl₀.ne'), hm₀, d, ?_,
    hd', hs, derivative_unit hd', derivative_unit (separates_inverse (d := d) hq' hd'),
    fun i ↦ derivative_unit (hs i)⟩
  · refine hd.unit_spec.trans ?_
    simp only [map_add, map_mul, map_pow, hρ, C]
    rfl

end Fibre
end ScottishNine.Perturb
end
