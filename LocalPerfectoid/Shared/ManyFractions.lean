module

public import LocalPerfectoid.Shared.SingleFraction

/-!
# Perfectoid rational charts by adjoining one fraction at a time

A finite list of rational inequalities can be imposed successively. First
invert the common denominator, with a bound for its inverse coming from
a sufficiently high power of a pseudouniformiser with compatible roots.
At every later step the denominator is already a unit. The original
completed localisation is a continuous retract of the resulting tower.
-/

public section
namespace LocalPerfectoid.ScottishBook.Step

open TauCeti.Huber TauCeti.Perfectoid LocalPerfectoid.Sparse

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A]

private theorem next_step
    {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E] [NonarchimedeanRing E]
    [CompleteSpace E] [T2Space E] (ρ : A →+* E) (hρ : Continuous ρ) (f g : A)
    (hf : Good p f) (hg : Good p g) (hu : IsUnit f ∨ IsUnit g)
    (hgu : IsUnit (ρ g)) (hb : IsPowerBounded (ρ f * ↑hgu.unit⁻¹)) :
    ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
      (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B)
      (_ : T2Space B) (_ : IsPerfectoidTateRing p B) (α : A →+* B) (β : B →+* E),
      Continuous α ∧ Continuous β ∧ β.comp α = ρ ∧
      ∃ h : IsUnit (α g), IsPowerBounded (α f * ↑h.unit⁻¹) := by
  classical
  let T : Finset A := {f,g}
  have hT : Ideal.span (T : Set A) = ⊤ := by
    rcases hu with hu|hu
    · exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp [T])) hu
    · exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp [T])) hu
  let d : RationalChart A := ⟨g,T,hT⟩
  have hm : f ∈ d.nums := by simp [d,T]
  have hm' : ∀ t ∈ d.nums, t = f ∨ t = d.den := by simp [d,T]
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  have hp : IsPerfectoidTateRing p (d.model P) := single p d P f hf hg hu hm hm'
  obtain ⟨β,hβ,he⟩ := d.extend P ρ hρ hgu (by
    intro t ht
    rcases hm' t ht with h|h
    · rw [h]
      exact hb
    · rw [h]
      change IsPowerBounded (ρ g * ↑hgu.unit⁻¹)
      rw [hgu.mul_val_inv]
      exact isPowerBounded_one)
  exact ⟨d.model P,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,hp,d.ι P,β,d.continuous_ι P,hβ,he,d.isUnit_ι P,
    d.isPowerBounded_fraction P f hm⟩

private theorem factor_steps (c : RationalChart A)
    (P : PairOfDefinition A) (hg : Good p c.den) (hf : ∀ t ∈ c.nums, Good p t)
    (T : Finset A) (hT : T ⊆ c.nums) :
    ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
      (_ : IsTopologicalRing B) (_ : IsTateRing B) (_ : CompleteSpace B)
      (_ : T2Space B) (_ : IsPerfectoidTateRing p B)
      (α : A →+* B) (β : B →+* c.model P), Continuous α ∧ Continuous β ∧
      β.comp α = c.ι P ∧ ∃ h : IsUnit (α c.den),
      ∀ t ∈ T, IsPowerBounded (α t * ↑h.unit⁻¹) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨π⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
    have h := (π.isPseudoUniformizer_root_zero.map (c.continuous_ι P)).isTopologicallyNilpotent
        |>.mul_const (↑(c.isUnit_ι P).unit⁻¹)
    rw [zero_mul] at h
    obtain ⟨n,hn⟩ := (h.eventually_mem
      ((isOpen_powerBoundedSubring _).mem_nhds (zero_mem _))).exists
    have hgood : Good p (π.root 0 ^ n) := good_of_roots (fun i ↦ π.root i ^ n) rfl
      (fun i ↦ by rw [pow_right_comm, π.root_succ_pow])
    obtain ⟨B,b,us,ga,tr,ta,cm,t2,hp,α,β,hα,hβ,he,hu,-⟩ :=
      next_step (c.ι P) (c.continuous_ι P) _ c.den hgood hg
        (Or.inl (π.isPseudoUniformizer_root_zero.isUnit.pow n)) (c.isUnit_ι P)
        (by rw [map_pow]; exact mem_powerBoundedSubring.mp hn)
    exact ⟨B,b,us,ga,tr,ta,cm,t2,hp,α,β,hα,hβ,he,hu,by simp⟩
  | @insert a T _ ih =>
    have ha := hT (Finset.mem_insert_self a T)
    obtain ⟨B,b,us,ga,tr,ta,cm,t2,hp,α,β,hα,hβ,he,hu,hb⟩ :=
      ih ((Finset.subset_insert a T).trans hT)
    have hu' : IsUnit (β.comp α c.den) := hu.map β
    have hb' : IsPowerBounded (β (α a) * ↑hu'.unit⁻¹) := by
      change IsPowerBounded (β.comp α a * ↑hu'.unit⁻¹)
      revert hu'
      rw [he]
      exact fun _ ↦ c.isPowerBounded_fraction P a ha
    obtain ⟨D,d,uD,gD,rD,tD,cD,sD,hD,i,j,hi,hj,hji,huid,hbd⟩ :=
      next_step β hβ (α a) (α c.den) ((hf a ha).map α hα) (hg.map α hα)
        (.inr hu) hu' hb'
    refine ⟨D,d,uD,gD,rD,tD,cD,sD,hD,i.comp α,j,hi.comp hα,hj,?_,huid,?_⟩
    · rw [← RingHom.comp_assoc, hji, he]
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact hbd
    have hmap := (hb t ht).map_of_isTateRing hi.continuousAt
    have hInv : i (↑hu.unit⁻¹ : B) = (↑huid.unit⁻¹ : D) := by
      apply huid.mul_left_cancel
      rw [← map_mul, hu.mul_val_inv, map_one, huid.mul_val_inv]
    rw [map_mul,hInv] at hmap
    exact hmap

/-- Perfectoidness of completed rational localisations when all the data
have compatible roots up to a power-bounded unit with power-bounded inverse. -/
theorem many (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A] (c : RationalChart A)
    (P : PairOfDefinition A) (hg : Good p c.den) (hf : ∀ t ∈ c.nums, Good p t) :
    c.Perfectoid P p := by
  obtain ⟨B,b,us,ga,tr,ta,cm,t2,hp,α,β,hα,hβ,he,hu,hb⟩ :=
    factor_steps c P hg hf c.nums (fun _ h ↦ h)
  obtain ⟨i,hi,hι⟩ := c.extend P α hα hu hb
  have hbi : β.comp i = RingHom.id _ := by
    apply c.eq_id P _ (hβ.comp hi)
    rw [RingHom.comp_assoc,hι,he]
  exact perfectoid_of_continuous_retract p i β hi hβ hbi

end LocalPerfectoid.ScottishBook.Step
