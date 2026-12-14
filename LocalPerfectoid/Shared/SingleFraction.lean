module
public import LocalPerfectoid.Shared.FractionStep

/-! # Rational localisation at a single fraction with compatible roots -/
@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Step
open LocalPerfectoid.Sparse TauCeti TauCeti.Huber TauCeti.Perfectoid
open UniformSpace Topology

variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A]

theorem single_integral (f g : ℕ → powerBoundedSubring A)
    (hu : IsUnit (f 0 : A) ∨ IsUnit (g 0 : A))
    (hf : ∀ n, f (n+1)^p = f n) (hg : ∀ n, g (n+1)^p = g n)
    (P : PairOfDefinition A) (T : Finset A)
    (ht : (f 0 : A) ∈ T) (hT : ∀ t ∈ T, t = (f 0 : A) ∨ t = (g 0 : A))
    (hs : Ideal.span (T : Set A) = ⊤) :
    (RationalChart.mk (g 0 : A) T hs).Perfectoid P p := by
  let S := Localization.Away (g 0 : A)
  let j := algebraMap A S
  have hgu (n : ℕ) : IsUnit (j (g n : A)) := by
    rw [← isUnit_pow_iff (pow_ne_zero n hp.out.ne_zero),← map_pow,← Subring.coe_pow,
      at_zero g hg]
    exact IsLocalization.Away.algebraMap_isUnit _
  let x (n : ℕ) := (↑(hgu n).unit⁻¹ : S) * j (f n)
  have hx (n : ℕ) : j (g n) * x n = j (f n) := Units.mul_inv_cancel_left (hgu n).unit _
  have hx' (n : ℕ) : x (n+1)^p = x n := by
    apply (hgu n).mul_left_cancel
    rw [hx, ← hg n,Subring.coe_pow,map_pow,← mul_pow,hx,← map_pow,← Subring.coe_pow,hf]
  let c := RationalChart.mk (g 0 : A) T hs
  exact precompletion f g hu hf hg x hx hx' P T ht hT (c.hden P)

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A] in
private theorem make_integral (π : PseudoUniformizerRoots p A) (m : ℕ) (r : ℕ → A)
    (h : ∀ n, r (n+1)^p = r n) (hb : π.root 0 ^ m * r 0 ∈ powerBoundedSubring A) :
    ∃ R : ℕ → powerBoundedSubring A, (R 0:A) = π.root 0 ^ m * r 0 ∧
      ∀ n, R (n+1)^p = R n := by
  let s (n : ℕ) := π.root n ^ m * r n
  have hs (n : ℕ) : s (n+1)^p = s n := by
    simp only [s,mul_pow,pow_right_comm (π.root (n+1)) m p,π.root_succ_pow,h]
  have H (n : ℕ) : s n ∈ powerBoundedSubring A := by
    apply mem_powerBoundedSubring.mpr
    apply IsPowerBounded.of_pow (pow_ne_zero n hp.out.ne_zero)
    rw [at_zero s hs]
    exact mem_powerBoundedSubring.mp hb
  exact ⟨fun n ↦ ⟨s n,H n⟩,rfl,fun n ↦ Subtype.ext (hs n)⟩

private theorem scale_pair (a b : A) (ha : Good p a) (hb : Good p b) :
    ∃ (f g : ℕ → powerBoundedSubring A) (u v : Aˣ),
      (∀ n, f (n+1)^p = f n) ∧ (∀ n, g (n+1)^p = g n) ∧
      (f 0:A) = a * u ∧ (g 0:A) = b * v ∧
      IsPowerBounded ((u:A) * ↑v⁻¹) ∧ IsPowerBounded ((v:A) * ↑u⁻¹) := by
  obtain ⟨u,hu,hu',r,hr,hr'⟩ := ha
  obtain ⟨v,hv,hv',s,hs,hs'⟩ := hb
  obtain ⟨π⟩ := (inferInstance : Nonempty (PseudoUniformizerRoots p A))
  have h : IsBounded ({r 0,s 0} : Set A) := by
    simpa using (isBounded_singleton (s 0)).union (isBounded_singleton (r 0))
  obtain ⟨n, hn⟩ := h.exists_pow_mul_subset π.isPseudoUniformizer_root_zero.isTopologicallyNilpotent
    ((isOpen_powerBoundedSubring A).mem_nhds (powerBoundedSubring A).zero_mem)
  obtain ⟨f,hf,hf'⟩ := make_integral π n r hr' (hn (Set.mul_mem_mul rfl (by simp)))
  obtain ⟨g,hg,hg'⟩ := make_integral π n s hs' (hn (Set.mul_mem_mul rfl (by simp)))
  let d := (π.isPseudoUniformizer_root_zero.isUnit.pow n).unit
  refine ⟨f,g,u*d,v*d,hf',hg',?_,?_,?_,?_⟩
  · rw [hf,hr,Units.val_mul,mul_comm (π.root 0 ^ n),mul_assoc]
    rfl
  · rw [hg,hs,Units.val_mul,mul_comm (π.root 0 ^ n),mul_assoc]
    rfl
  · rw [← Units.val_mul,mul_inv_rev,← mul_assoc,mul_inv_cancel_right,Units.val_mul]
    exact hu.mul hv'
  · rw [← Units.val_mul,mul_inv_rev,← mul_assoc,mul_inv_cancel_right,Units.val_mul]
    exact hv.mul hu'

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
private theorem transfer (c d : RationalChart A) (P : PairOfDefinition A) (f a : A)
    (h : ∀ t ∈ c.nums, t = f ∨ t = c.den) (ha : a ∈ d.nums)
    (u v : Aˣ) (hu : a = f * u) (hv : d.den = c.den * v)
    (hb : IsPowerBounded ((v:A) * ↑u⁻¹)) :
    ∃ φ : c.model P →+* d.model P, Continuous φ ∧ φ.comp (c.ι P) = d.ι P := by
  let j := d.ι P
  have hunit : IsUnit (j d.den) := d.isUnit_ι P
  have hden : IsUnit (j c.den) := by
    apply isUnit_of_dvd_unit _ hunit
    rw [congrArg j hv,map_mul];exact dvd_mul_right _ _
  apply c.extend P j (d.continuous_ι P) hden
  intro t ht
  rcases h t ht with h'|h'
  · rw [h']
    have he : j f * (↑hden.unit⁻¹ : d.model P) =
        (j a * ↑hunit.unit⁻¹) * j ((v:A) * ↑u⁻¹) := by
      apply hunit.mul_left_cancel
      rw [← mul_assoc (j d.den) (j a * _),mul_left_comm (j d.den) (j a),hunit.mul_val_inv,mul_one,
        ← map_mul,hu,show f * (u:A) * ((v:A) * ↑u⁻¹) = f*v by
          rw [mul_comm (v:A),← mul_assoc, mul_assoc f, Units.mul_inv,mul_one]]
      conv_lhs => lhs; rw [congrArg j hv,map_mul]
      rw [map_mul, mul_comm (j c.den),mul_assoc,mul_left_comm (j c.den),
        hden.mul_val_inv,mul_one,mul_comm]
    rw [he]
    exact (d.isPowerBounded_fraction P a ha).mul
      (hb.map_of_isTateRing (d.continuous_ι P).continuousAt)
  · rw [h',hden.mul_val_inv]
    exact isPowerBounded_one

/-- Perfectoidness of a single rational localisation for a fraction
whose two entries have compatible p-power roots up to bounded units. -/
theorem single (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A] (c : RationalChart A) (P : PairOfDefinition A)
    (f : A) (hf : Good p f) (hg : Good p c.den) (hu : IsUnit f ∨ IsUnit c.den)
    (hm : f ∈ c.nums) (he : ∀ t ∈ c.nums, t = f ∨ t = c.den) : c.Perfectoid P p := by
  classical
  obtain ⟨a,b,u,v,ha,hb,ha',hb',huv,hvu⟩ := scale_pair f c.den hf hg
  let T : Finset A := {(a 0:A),(b 0:A)}
  have haT : (a 0:A) ∈ T := by simp [T]
  have hbT : (b 0:A) ∈ T := by simp [T]
  have hT : ∀ t ∈ T, t = (a 0:A) ∨ t = (b 0:A) := by simp [T]
  have hu' : IsUnit (a 0:A) ∨ IsUnit (b 0:A) := by
    rw [ha',hb']
    exact hu.imp (fun h ↦ h.mul u.isUnit) (fun h ↦ h.mul v.isUnit)
  have hspan : Ideal.span (T:Set A) = ⊤ := hu'.elim
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span haT))
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span hbT))
  let d := RationalChart.mk (b 0:A) T hspan
  have hperf : IsPerfectoidTateRing p (d.model P) := single_integral a b hu' ha hb P T haT hT hspan
  obtain ⟨j,hj,ej⟩ := transfer c d P f _ he haT u v ha' hb' hvu
  have hfi : f = (a 0:A)*↑u⁻¹ := by rw [ha',mul_assoc,Units.mul_inv,mul_one]
  have hgi : c.den = (b 0:A)*↑v⁻¹ := by rw [hb',mul_assoc,Units.mul_inv,mul_one]
  obtain ⟨k,hk,ek⟩ := transfer d c P (a 0:A) f hT hm u⁻¹ v⁻¹ hfi hgi
    (by rw [inv_inv,mul_comm];exact huv)
  exact perfectoid_of_continuous_retract p j k hj hk (c.eq_id P _ (hk.comp hj)
    (by rw [RingHom.comp_assoc,ej,ek]))

end LocalPerfectoid.ScottishBook.Step
end
