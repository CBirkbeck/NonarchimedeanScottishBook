module

public import LocalPerfectoid.Shared.ChangeBound
public import TauCeti.RingTheory.Huber.Uniform

/-!
# Closed multiplication detected by small endomorphisms

If the images of f under endomorphisms uniformly close to the identity
generate the unit ideal, multiplication by f is a closed embedding. The
proof uses powers of a test element and works without a choice of norm
or any restriction on the characteristic.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.ScottishBook.Taylor32
open TauCeti.Huber TauCeti.Perfectoid Filter Topology
open scoped Pointwise

variable {D : Type} [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D]
set_option maxHeartbeats 800000

/-- The endomorphism moves the power-bounded subring by at most π². -/
def Small (π : Dˣ) (φ : D →+* D) : Prop :=
  Continuous φ ∧ ∀ z : D, IsPowerBounded z →
    IsPowerBounded (((↑π⁻¹ : D)^2) * (z - φ z))

private def bounds (f : D) (π : Dˣ) : Ideal D where
  carrier := {b | ∀ w : D, ∀ᶠ n : ℕ in atTop, ∃ U ∈ 𝓝 (0 : D),
    ∀ z : D, IsPowerBounded z → f * z ∈ U →
      IsPowerBounded (w * b * ((↑π⁻¹ : D) * z)^n)}
  zero_mem' := by
    intro w
    exact Eventually.of_forall fun n => ⟨Set.univ,univ_mem,fun z _ _ => by
      simpa only [mul_zero,zero_mul] using (isPowerBounded_zero (M := D))⟩
  add_mem' := by
    intro x y hx hy w
    filter_upwards [hx w,hy w] with n hn hn'
    obtain ⟨U,hU,h⟩ := hn
    obtain ⟨V,hV,k⟩ := hn'
    refine ⟨U ∩ V,inter_mem hU hV,fun z hz ⟨hz₁,hz₂⟩ => ?_⟩
    rw [mul_add,add_mul]
    exact (h z hz hz₁).add (k z hz hz₂)
  smul_mem' := by
    intro a b hb w
    simpa only [smul_eq_mul, mul_assoc] using hb (w*a)

private theorem mem_bounds {π : Dˣ} (hp : IsTopologicallyNilpotent (π : D))
    (f : D) (φ : D →+* D) (h : Small π φ) : φ f ∈ bounds f π := by
  intro w
  have hw := hp.mul_const (w * φ f)
  rw [zero_mul] at hw
  filter_upwards [hw.eventually_mem
    ((isOpen_powerBoundedSubring D).mem_nhds (zero_mem _))] with n hn
  let g := fun z : D => w * (↑π⁻¹ : D)^n * φ z
  have hg : Tendsto g (𝓝 0) (𝓝 0) := by
    have hc : Continuous g := continuous_const.mul h.1
    simpa only [show g 0 = 0 by simp [g]] using hc.tendsto 0
  refine ⟨g ⁻¹' (powerBoundedSubring D : Set D),hg
    ((isOpen_powerBoundedSubring D).mem_nhds (zero_mem _)),fun z hz hz' => ?_⟩
  let d := (↑π⁻¹ : D)^2 * (z - φ z)
  have hd : IsPowerBounded d := h.2 z hz
  let y := (π : D)^2 * d
  have hy : IsPowerBounded y := ((IsPowerBounded.of_isTopologicallyNilpotent hp).pow 2).mul hd
  have hey : y = z - φ z := by
    dsimp [y,d]
    rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow,one_mul]
  obtain ⟨q,hq⟩ := sub_dvd_pow_sub_pow
    (⟨z,mem_powerBoundedSubring.mpr hz⟩ : powerBoundedSubring D)
    (⟨y,mem_powerBoundedSubring.mpr hy⟩ : powerBoundedSubring D) n
  have eq : z^n - y^n = (z - y) * (q : D) := congrArg Subtype.val hq
  have ez : z^n = y^n + φ z * (q:D) := by
    rw [hey,sub_sub_cancel] at eq
    rw [hey,add_comm]
    exact sub_eq_iff_eq_add.mp eq
  have eq' : w * φ f * ((↑π⁻¹ : D) * z)^n =
      ((π : D)^n * (w * φ f)) * d^n + g (f*z) * (q : D) := by
    have he : (↑π⁻¹ : D) * y = (π:D) * d := by
      change (↑π⁻¹ : D) * ((π : D)^2 * d) = _
      rw [sq, mul_assoc (π:D) (π:D), ← mul_assoc, Units.inv_mul, one_mul]
    rw [mul_pow,ez,mul_add,mul_add,← mul_pow,he,mul_pow]
    dsimp [g]
    rw [map_mul]
    ring
  rw [eq']
  exact ((mem_powerBoundedSubring.mp hn).mul (hd.pow n)).add
    ((mem_powerBoundedSubring.mp hz').mul (mem_powerBoundedSubring.mp q.property))


private theorem control [IsUniform D] {π : Dˣ}
    (hp : IsTopologicallyNilpotent (π : D)) {f : D} (h : 1 ∈ bounds f π) :
    ∃ m : ℕ, ∀ z : D, IsPowerBounded ((↑π⁻¹ : D)^m * (f*z)) → IsPowerBounded z := by
  obtain ⟨n,⟨U,hU,hz⟩,hn⟩ := ((show ∀ᶠ n : ℕ in atTop, ∃ U ∈ 𝓝 (0 : D),
    ∀ z : D, IsPowerBounded z → f*z ∈ U →
    IsPowerBounded ((1 : D)*1*((↑π⁻¹ : D) * z)^n) from h 1).and (eventually_gt_atTop 0)).exists
  obtain ⟨m,hm⟩ := IsBounded.exists_pow_mul_subset
    IsUniform.isBounded_powerBoundedSubring hp hU
  refine ⟨m,fun z hy => ?_⟩
  have ht := hp.mul_const z
  rw [zero_mul] at ht
  obtain ⟨k,hk⟩ := (ht.eventually_mem
    ((isOpen_powerBoundedSubring D).mem_nhds (zero_mem _))).exists
  have H : IsPowerBounded ((π:D)^k * z) := mem_powerBoundedSubring.mp hk
  clear hk
  induction k with
  | zero => simpa using H
  | succ k ih =>
    apply ih
    have hmul : f * ((π : D)^(k+1) * z) ∈ U := by
      have he : f * ((π : D)^(k+1) * z) =
          (π : D)^m * ((π : D)^(k+1) * ((↑π⁻¹ : D)^m * (f*z))) := by
        rw [mul_left_comm ((↑π : D)^m), ← mul_assoc ((↑π : D)^m), ← mul_pow,
          Units.mul_inv,one_pow,one_mul]
        ring
      rw [he]
      exact hm (Set.mul_mem_mul (Set.mem_singleton _)
        (mem_powerBoundedSubring.mpr
          (((IsPowerBounded.of_isTopologicallyNilpotent hp).pow _).mul hy)))
    have he := hz _ H hmul
    rw [one_mul,one_mul,pow_succ', mul_assoc (π:D), ← mul_assoc,Units.inv_mul,one_mul] at he
    exact IsPowerBounded.of_pow hn.ne' he

/-- Strictness detected by a small action on a complete uniform Tate ring. -/
theorem strict_of_span {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [IsUniform A] [CompleteSpace A] [T2Space A]
    {π : Aˣ} (hp : IsTopologicallyNilpotent (π : A)) (f : A)
    (h : Ideal.span {b : A | ∃ φ : A →+* A, Small π φ ∧ b = φ f} = ⊤) :
    IsClosedEmbedding (fun z : A => f*z) := by
  have hm : 1 ∈ bounds f π := by
    suffices Ideal.span {b : A | ∃ φ : A →+* A, Small π φ ∧ b = φ f} ≤ bounds f π by
      rw [h] at this
      exact this trivial
    exact Ideal.span_le.mpr (by rintro _ ⟨φ,hφ,rfl⟩; exact mem_bounds hp f φ hφ)
  obtain ⟨m,hb⟩ := control hp hm
  let F := AddMonoidHom.mulLeft f
  have hc : Continuous F := continuous_const.mul continuous_id
  have hi : IsInducing F := by
    refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr <| le_antisymm
      (by simpa only [map_zero] using (hc.tendsto 0).le_comap) ?_
    intro U hU
    obtain ⟨k,hk⟩ := IsBounded.exists_pow_mul_subset
      IsUniform.isBounded_powerBoundedSubring hp hU
    let g : A → A := fun z => (↑π⁻¹ : A)^m * ((↑π⁻¹ : A)^k*z)
    have hg : Continuous g := continuous_const.mul (continuous_const.mul continuous_id)
    have hg₀ : Tendsto g (𝓝 0) (𝓝 0) := by
      simpa only [show g 0 = 0 by simp [g]] using hg.tendsto 0
    refine mem_comap.mpr ⟨g ⁻¹' (powerBoundedSubring A : Set A),hg₀
      ((isOpen_powerBoundedSubring A).mem_nhds (zero_mem _)),fun z hz => ?_⟩
    have hz' : IsPowerBounded (g (f*z)) := mem_powerBoundedSubring.mp hz
    dsimp [g] at hz'
    rw [mul_left_comm _ f] at hz'
    have he : z = (π : A)^k * ((↑π⁻¹ : A)^k*z) := by
      rw [← mul_assoc,← mul_pow,Units.mul_inv,one_pow,one_mul]
    rw [he]
    exact hk (Set.mul_mem_mul (Set.mem_singleton _) (mem_powerBoundedSubring.mpr (hb _ hz')))
  exact (AddMonoidHom.isUniformEmbedding_of_isEmbedding hi.isEmbedding).isClosedEmbedding

end LocalPerfectoid.ScottishBook.Taylor32
