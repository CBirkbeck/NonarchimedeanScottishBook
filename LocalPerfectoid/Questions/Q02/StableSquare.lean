module

public import LocalPerfectoid.Questions.Q02.Iterate
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.StableUniform

/-!
# Stable uniformity from an exact perfectoid presentation

Adapt the finite tower argument of Shared.ManyFractions. Normalising
by either unit gives a Laurent equation at each stage. No compatible
system of roots in the base ring is used. Finally uniformity descends
along a continuous retraction of Tate rings.
-/

@[expose] public section
namespace ScottishBook.Question02.Graph.Presented

open TauCeti.Huber TauCeti.Perfectoid LocalPerfectoid.Sparse

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A]

omit [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
  [CompleteSpace A] [T2Space A] in
private theorem rescale {R : Type} [CommRing R] (φ : A →+* R) (f g : A) (x : Aˣ)
    (hu : IsUnit (φ g)) (hv : IsUnit (φ (g * x))) :
    φ (f * x) * ↑hv.unit⁻¹ = φ f * ↑hu.unit⁻¹ := by
  apply hv.mul_left_cancel
  rw [← mul_assoc, mul_comm (φ (g * x)), mul_assoc, hv.mul_val_inv, mul_one]
  rw [map_mul, map_mul, mul_mul_mul_comm, mul_comm (φ g), mul_assoc, mul_comm (φ x),
    ← mul_assoc, mul_assoc (φ f), ← mul_assoc (φ g), hu.mul_val_inv, one_mul]

private theorem next_step (H : Presented p A)
    {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E] [NonarchimedeanRing E]
    [CompleteSpace E] [T2Space E] (ρ : A →+* E) (hρ : Continuous ρ) (f g : A)
    (hu : IsUnit f ∨ IsUnit g)
    (hgu : IsUnit (ρ g)) (hb : IsPowerBounded (ρ f * ↑hgu.unit⁻¹)) :
    ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
      (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B)
      (_ : T2Space B) (_ : Presented p B) (α : A →+* B) (β : B →+* E),
      Continuous α ∧ Continuous β ∧ β.comp α = ρ ∧
      ∃ h : IsUnit (α g), IsPowerBounded (α f * ↑h.unit⁻¹) := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : Aˣ, f * x = 1 ∨ g * x = 1 := by
    rcases hu with h | h
    · exact ⟨h.unit⁻¹, Or.inl h.mul_val_inv⟩
    · exact ⟨h.unit⁻¹, Or.inr h.mul_val_inv⟩
  let d := cut (f * x) (g * x) hx
  have hm : f * x ∈ d.nums := by simp [d, cut]
  have hm' : ∀ t ∈ d.nums, t = f * x ∨ t = d.den := by simp [d, cut]
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  have hp : Presented p (d.model P) := H.laurent P _ _ hx
  have hv : IsUnit (ρ (g * x)) := by rw [map_mul]; exact hgu.mul (x.isUnit.map ρ)
  obtain ⟨β, hβ, he⟩ := d.extend P ρ hρ hv (by
    intro t ht
    rcases hm' t ht with ht | ht
    · rw [ht]
      exact (congrArg (fun y : E ↦ IsPowerBounded y) (rescale ρ f g x hgu hv)).mpr hb
    · rw [ht]
      change IsPowerBounded (ρ (g * x) * ↑hv.unit⁻¹)
      rw [hv.mul_val_inv]
      exact isPowerBounded_one)
  have hw := d.isUnit_ι P
  have hg : IsUnit (d.ι P g) := by
    change IsUnit (d.ι P (g * x)) at hw
    rw [map_mul] at hw
    exact isUnit_of_mul_isUnit_left hw
  refine ⟨d.model P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hp, d.ι P, β, d.continuous_ι P, hβ, he, hg, ?_⟩
  rw [← rescale (d.ι P) f g x hg hw]
  exact d.isPowerBounded_fraction P _ hm

private theorem factor_steps (H : Presented p A) (c : RationalChart A)
    (P : PairOfDefinition A)
    (T : Finset A) (hT : T ⊆ c.nums) :
    ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
      (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B)
      (_ : T2Space B) (_ : Presented p B)
      (α : A →+* B) (β : B →+* c.model P), Continuous α ∧ Continuous β ∧
      β.comp α = c.ι P ∧ ∃ h : IsUnit (α c.den),
      ∀ t ∈ T, IsPowerBounded (α t * ↑h.unit⁻¹) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
    have h := (hπ.map (c.continuous_ι P)).isTopologicallyNilpotent
        |>.mul_const (↑(c.isUnit_ι P).unit⁻¹)
    rw [zero_mul] at h
    obtain ⟨n, hn⟩ := (h.eventually_mem
      ((isOpen_powerBoundedSubring _).mem_nhds (zero_mem _))).exists
    obtain ⟨B, b, us, ga, tr, ta, cm, t2, hp, α, β, hα, hβ, he, hu, -⟩ :=
      next_step H (c.ι P) (c.continuous_ι P) (π ^ n) c.den
        (Or.inl (hπ.isUnit.pow n)) (c.isUnit_ι P)
        (by rw [map_pow]; exact mem_powerBoundedSubring.mp hn)
    exact ⟨B, b, us, ga, tr, ta, cm, t2, hp, α, β, hα, hβ, he, hu, by simp⟩
  | @insert a T _ ih =>
    have ha := hT (Finset.mem_insert_self a T)
    obtain ⟨B, b, us, ga, tr, ta, cm, t2, hp, α, β, hα, hβ, he, hu, hb⟩ :=
      ih ((Finset.subset_insert a T).trans hT)
    have hu' : IsUnit (β.comp α c.den) := hu.map β
    have hb' : IsPowerBounded (β (α a) * ↑hu'.unit⁻¹) := by
      change IsPowerBounded (β.comp α a * ↑hu'.unit⁻¹)
      revert hu'
      rw [he]
      exact fun _ ↦ c.isPowerBounded_fraction P a ha
    obtain ⟨D, d, uD, gD, rD, tD, cD, sD, hD, i, j, hi, hj, hji, huid, hbd⟩ :=
      next_step hp β hβ (α a) (α c.den)
        (.inr hu) hu' hb'
    refine ⟨D, d, uD, gD, rD, tD, cD, sD, hD, i.comp α, j, hi.comp hα, hj, ?_, huid, ?_⟩
    · rw [← RingHom.comp_assoc, hji, he]
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hbd
    have hmap := (hb t ht).map_of_isTateRing hi.continuousAt
    have hInv : i (↑hu.unit⁻¹ : B) = (↑huid.unit⁻¹ : D) := by
      apply huid.mul_left_cancel
      rw [← map_mul, hu.mul_val_inv, map_one, huid.mul_val_inv]
    rw [map_mul, hInv] at hmap
    exact hmap

/-- Localising an arbitrary rational datum gives a continuous retract
of a ring obtained by finitely many Laurent steps. -/
theorem uniform_chart (H : Presented p A) (c : RationalChart A) (P : PairOfDefinition A) :
    IsUniform (c.model P) := by
  obtain ⟨B, b, us, ga, tr, ta, cm, t2, hp, α, β, hα, hβ, he, hu, hb⟩ :=
    H.factor_steps c P c.nums (fun _ h ↦ h)
  obtain ⟨i, hi, hι⟩ := c.extend P α hα hu hb
  have hbi : β.comp i = RingHom.id _ := by
    apply c.eq_id P _ (hβ.comp hi)
    rw [RingHom.comp_assoc, hι, he]
  apply isUniform_iff.mpr
  apply ((isUniform_iff.mp hp.uniform).image_of_isTateRing hβ.continuousAt).subset
  intro x hx
  change IsPowerBounded x at hx
  exact ⟨i x, hx.map_of_isTateRing hi.continuousAt, RingHom.congr_fun hbi x⟩

/-- A continuous exact difference square with three perfectoid local
terms implies stable uniformity of the complete Hausdorff Tate base. -/
theorem stable (H : Presented p A) : IsStablyUniform A := by
  constructor
  intro P T s hT
  exact H.uniform_chart ⟨s, T, IsTateRing.eq_top_of_isOpen hT⟩ P

/-- The statement concerns the topological structure presheaf on all opens. -/
theorem sheafy (H : Presented p A) : IsSheafyRing A := by
  have := H.stable
  exact isSheafyRing_of_isStablyUniform

theorem sheafy_plus (H : Presented p A) {Aplus : Subring A}
    (h : IsRingOfIntegralElements Aplus) : IsSheafyForEveryPresentation Aplus := by
  have := H.stable
  exact isSheafyForEveryPresentation_of_isStablyUniform h

end ScottishBook.Question02.Graph.Presented
end
