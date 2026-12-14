module
public import LocalPerfectoid.Shared.ChangeBound

/-! # Simultaneous change of rational chart data -/
public section
namespace LocalPerfectoid.ScottishBook.Step
open TauCeti.Huber TauCeti.Perfectoid LocalPerfectoid.Sparse Topology Filter

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]

private theorem transfer {π : Bˣ} (hp : IsTopologicallyNilpotent (π:B)) {g g' x x' t : B}
    (hg : Close π t g g') (hx : Close π t x x') (hu : IsUnit g)
    (ht : IsPowerBounded (t * ↑hu.unit⁻¹)) (hb : IsPowerBounded (x * ↑hu.unit⁻¹)) :
    ∃ h : IsUnit g', IsPowerBounded (t * ↑h.unit⁻¹) ∧ IsPowerBounded (x' * ↑h.unit⁻¹) := by
  obtain ⟨h,H⟩ := hg.unit hp hu ht
  refine ⟨h,?_,?_⟩
  · simpa only [← mul_assoc, mul_assoc t _ g, hu.val_inv_mul,mul_one] using ht.mul H
  · simpa only [← mul_assoc, mul_assoc x' _ g, hu.val_inv_mul,mul_one] using
      (hx.bound hp hu.unit hb ht).mul H

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A]

theorem changeChart (c : RationalChart A) (P : PairOfDefinition A)
    (π : PseudoUniformizerRoots p A) (k : ℕ)
    (ht : IsPowerBounded (c.ι P (π.root 0 ^ k) * ↑(c.isUnit_ι P).unit⁻¹))
    (f : A → A) (hf : ∀ a, Good p (f a))
    (he : ∀ {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
      [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
      (ρ : A →+* B), Continuous ρ → ∀ a : A,
      Close (Units.map ρ.toMonoidHom π.isPseudoUniformizer_root_zero.isUnit.unit)
        (ρ (π.root 0 ^ k)) (ρ a) (ρ (f a))) : c.Perfectoid P p := by
  classical
  let t := π.root 0 ^ k
  let d : RationalChart A := ⟨f c.den, insert t (c.nums.image f),
    Ideal.eq_top_of_isUnit_mem _
      (Ideal.subset_span (Finset.mem_insert_self _ _)) (π.isPseudoUniformizer_root_zero.isUnit.pow k)⟩
  have hd : IsPerfectoidTateRing p (d.model P) := by
    apply many p d P (hf _)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact good_of_roots (fun i ↦ π.root i ^ k) rfl
        (fun i ↦ by rw [pow_right_comm, π.root_succ_pow])
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
      exact hf _
  have hc := he (c.ι P) (c.continuous_ι P)
  have H := he (d.ι P) (d.continuous_ι P)
  have hcπ := π.isPseudoUniformizer_root_zero.isTopologicallyNilpotent.map (c.continuous_ι P)
  have hdπ := π.isPseudoUniformizer_root_zero.isTopologicallyNilpotent.map (d.continuous_ι P)
  obtain ⟨h,ht',-⟩ := transfer hcπ (hc c.den) (hc _) (c.isUnit_ι P) ht ht
  obtain ⟨β,hβ,hβι⟩ := d.extend P (c.ι P) (c.continuous_ι P) h (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ht'
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_,_,hb⟩ := transfer hcπ (hc c.den) (hc a) (c.isUnit_ι P) ht
      (c.isPowerBounded_fraction P a ha)
    exact hb)
  have hu := d.isUnit_ι P
  have ht'' := d.isPowerBounded_fraction P t (Finset.mem_insert_self _ _)
  have hg := (H c.den).symm hdπ
  obtain ⟨h',-⟩ := hg.unit hdπ hu ht''
  obtain ⟨i,hi,hiι⟩ := c.extend P (d.ι P) (d.continuous_ι P) h' (by
    intro a ha
    obtain ⟨_,_,hb⟩ := transfer hdπ hg ((H a).symm hdπ) hu ht''
      (d.isPowerBounded_fraction P (f a) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f ha)))
    exact hb)
  have hbi : β.comp i = RingHom.id _ := by
    apply c.eq_id P _ (hβ.comp hi)
    rw [RingHom.comp_assoc,hiι,hβι]
  exact perfectoid_of_continuous_retract p i β hi hβ hbi

end LocalPerfectoid.ScottishBook.Step
