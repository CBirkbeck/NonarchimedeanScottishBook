module

public import LocalPerfectoid.Questions.Q20.TwentyInterpolation
public import LocalPerfectoid.Questions.Q20.TwentyCRT
public import LocalPerfectoid.Questions.Q20.TwentyTopology

/-!
# Problem 20 for split extensions in mixed characteristic

Let B be any seminormal subalgebra of a finite power of A, containing the
diagonal. The one-equation approximation property on A° implies perfectoidness
of the uniform completion of B. No assumption on the conductors is required.
The approximation property is automatic when every ideal (f,p) of A° is principal.
-/

@[expose] public section
noncomputable section

namespace ScottishTwenty.Split
open TauCeti.Huber TauCeti.Perfectoid UniformSpace Topology Filter
open scoped nonZeroDivisors
open Collision Collision.RootLattice

variable {A ι : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] {p : ℕ} [hp : Fact p.Prime]
    [Fintype ι] (B : Subalgebra A (ι → A))

omit [IsUniformAddGroup A] in
theorem mem_plus (x : B) : x ∈ plus A B ↔ ∀ i, x.val i ∈ powerBoundedSubring A := by
  let S := powerBoundedSubring A
  let f := B.val.restrictScalars S
  have hinj : Function.Injective f := Subtype.val_injective
  rw [plus, mem_integralClosure_iff, ← isIntegral_algHom_iff f hinj]
  constructor
  · intro h i
    have hi : IsIntegral S (x.val i) := h.map (Pi.evalAlgHom S (fun _ : ι ↦ A) i)
    obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hi
    rw [← ha]
    exact a.property
  · intro h
    let g : (ι → S) →ₐ[S] (ι → A) := {
      toFun := fun a i ↦ (a i : A)
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
    let a : ι → S := fun i ↦ ⟨x.val i, h i⟩
    exact (IsIntegral.of_finite S a).map g

omit [IsUniformAddGroup A] in
theorem parameter_dvd (v : powerBoundedSubring A) (hv : IsUnit (v : A))
    (x : plus A B) (hx : ∀ i, ∃ c ∈ powerBoundedSubring A, x.val.val i = (v : A) * c) :
    parameter B v ∣ x := by
  have hu : IsUnit (algebraMap A B (v : A)) := hv.map _
  obtain ⟨a, ha⟩ := hu.dvd (a := x.val)
  refine ⟨⟨a, (mem_plus B a).mpr ?_⟩, Subtype.ext ha⟩
  intro i
  obtain ⟨c, hc, he⟩ := hx i
  rw [ha] at he
  change (v : A) * a.val i = _ at he
  rwa [hv.mul_right_inj.mp he]

variable [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]

theorem surjective_mod (ha : AlgebraicApproximation p (powerBoundedSubring A))
    (hs : SquareCube B) :
    ∃ v : powerBoundedSubring A, IsPseudoUniformizer (v : A) ∧
      v ^ p ∣ (p : powerBoundedSubring A) ∧
      ∀ x : plus A B, ∃ y : plus A B, parameter B v ^ p ∣ x - y ^ p := by
  let n := p + Fintype.card ι * cost ι p
  obtain ⟨w, k, h⟩ := rootLattice_scales ha
  obtain ⟨F, hF, _, _, hf, ht⟩ := h 0
  obtain ⟨D, hD, hu, hd, hf', ht'⟩ := h n
  have hscale : D.t ^ (p ^ n) = F.t := by rw [ht', ht, w.root_add_pow, Nat.add_zero]
  have hsize : n ≤ (p ^ n) * p := (Nat.lt_pow_self hp.out.one_lt).le.trans
    (Nat.le_mul_of_pos_right _ hp.out.pos)
  have hS : D.S = F.S := hD.trans hF.symm
  let v : powerBoundedSubring A := ⟨D.t ^ p, hD ▸ D.S.pow_mem D.ht p⟩
  have hv : IsPseudoUniformizer (v : A) :=
    isPseudoUniformizer_iff.mpr ⟨hu.isUnit.pow p, hu.isTopologicallyNilpotent.pow hp.out.ne_zero⟩
  refine ⟨v, hv, ?_, fun x ↦ ?_⟩
  · obtain ⟨a, ha', he⟩ := D.div
    refine ⟨⟨a, hD ▸ ha'⟩, Subtype.ext ?_⟩
    rw [pow_mul] at he
    exact he
  have hx (i) : x.val.val i ∈ D.S := hD.symm ▸ (mem_plus B _).mp x.property i
  obtain ⟨y, hy, he, hy'⟩ := compatible_root hd hf' hf hS hscale hsize
    (lattice_of_power_approximation ha) _ hx
  let b : B := ⟨y, interpolate hs x.val.property y hy'⟩
  let b' : plus A B := ⟨b, (mem_plus B b).mpr fun i ↦ hD ▸ hy i⟩
  refine ⟨b', ?_⟩
  rw [parameter, ← map_pow]
  apply parameter_dvd B (v ^ p) (by rw [Subring.coe_pow]; exact hv.isUnit.pow p)
  intro i
  obtain ⟨c, hc, hci⟩ := he i
  rw [pow_mul] at hci
  exact ⟨c, hD ▸ hc, hci⟩

end ScottishTwenty.Split

namespace ScottishTwenty
open TauCeti.Huber TauCeti.Perfectoid UniformSpace Topology Filter
open scoped nonZeroDivisors
open Collision Collision.RootLattice

variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsTateRing A] (B : Type) [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    {p : ℕ} [hp : Fact p.Prime]

/-- In an arbitrary integral extension it suffices to check Frobenius on
the integral closure before completion. Its root closure gives injectivity. -/
theorem completion_of_surjective (w : powerBoundedSubring A)
    (hw : IsPseudoUniformizer (w : A)) (v : powerBoundedSubring A)
    (hv : IsPseudoUniformizer (v : A)) (hd : v ^ p ∣ (p : powerBoundedSubring A))
    (hs : ∀ x : plus A B, ∃ y : plus A B, parameter B v ^ p ∣ x - y ^ p) :
    PerfectoidCompletion B w p hw := by
  let := localize B w hw
  let : UniformSpace B := awayUniformSpace (parameter B w) B
  let : IsUniformAddGroup B := isUniformAddGroup_awayUniformSpace (π := parameter B w)
  let : IsTopologicalRing B := isTopologicalRing_awayTopology (π := parameter B w)
  have basis := hasBasis_nhds_zero_awayTopology (π := parameter B w) (A := B)
  let : IsTateRing B := isTateRing_of_hasBasis basis
  let i := algebraMap (plus A B) B
  have hi : Function.Injective i := fun _ _ h ↦ Subtype.ext h
  have hu := isPseudoUniformizer_algebraMap_of_hasBasis basis
  have reg : parameter B w ∈ (plus A B)⁰ :=
    mem_nonZeroDivisors_of_injective hi hu.isUnit.mem_nonZeroDivisors
  have root (t : plus A B) (ht : IsUnit (i t)) (x : plus A B) (h : t ^ p ∣ x ^ p) :
      t ∣ x := (IsIntegrallyClosedIn.pow_dvd_pow_iff hp.out.ne_zero ht).mp h
  have hcont : Continuous (algebraMap A B) := by
    apply continuous_of_continuousAt_zero
    rw [ContinuousAt, map_zero]
    apply basis.tendsto_right_iff.mpr
    intro n _
    have hunit := (hw.isUnit.pow n)
    have hcv : Continuous (fun x : A ↦ (↑hunit.unit⁻¹ : A) * x) :=
      continuous_const.mul continuous_id
    have hn := ((isOpen_powerBoundedSubring A).preimage hcv).mem_nhds
      (show (0 : A) ∈ _ from by
        change (↑hunit.unit⁻¹ : A) * 0 ∈ powerBoundedSubring A
        rw [mul_zero]; exact (powerBoundedSubring A).zero_mem)
    filter_upwards [hn] with a ha
    let c : powerBoundedSubring A := ⟨_, ha⟩
    refine mem_awayNhd.mpr ⟨parameter B c, ?_⟩
    have he : w ^ n * c = ⟨a, by
      have h := (powerBoundedSubring A).mul_mem ((powerBoundedSubring A).pow_mem w.property n)
        c.property
      change (w : A) ^ n * ((↑hunit.unit⁻¹ : A) * a) ∈ powerBoundedSubring A at h
      rwa [← mul_assoc, hunit.mul_val_inv, one_mul] at h⟩ := by
      apply Subtype.ext
      change (w : A) ^ n * ((↑hunit.unit⁻¹ : A) * a) = a
      rw [← mul_assoc, hunit.mul_val_inv, one_mul]
    unfold parameter
    rw [← map_pow, ← map_mul, he]
    rfl
  have hv' : IsPseudoUniformizer (i (parameter B v)) := hv.map hcont
  refine ⟨isUniform_of_dvd_of_pow_dvd_pow basis hp.out.one_lt reg (root _ hu.isUnit),
    LocalPerfectoid.PerfectPoly.completion_perfectoid i hi
      (isOpen_range_algebraMap_of_hasBasis basis) (isBounded_range_algebraMap_of_hasBasis basis)
      hv' ?_ hs (root _ hv'.isUnit)⟩
  simpa only [map_pow, map_natCast] using map_dvd (algebraMap _ (plus A B)) hd

end ScottishTwenty

namespace ScottishTwenty.Split
open TauCeti.Huber TauCeti.Perfectoid Collision

variable {A ι : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] (p : ℕ) [hp : Fact p.Prime]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [Fintype ι] (B : Subalgebra A (ι → A))

/-- The desired mixed-characteristic conclusion for every seminormal subalgebra
of a finite power of the perfectoid base, assuming only one-equation approximation
on the base. No finite generation of the subalgebra is needed. -/
theorem perfectoid_of_approximation (ha : AlgebraicApproximation p (powerBoundedSubring A))
    (hs : SwanSeminormal B) (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    letI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_injective B.val Subtype.val_injective
    PerfectoidCompletion B w p hw := by
  let : Algebra.IsIntegral A B := Algebra.IsIntegral.of_injective B.val Subtype.val_injective
  have := IsPerfectoidTateRing.isReduced (R := A) p
  obtain ⟨v, hv, hd, hs'⟩ := surjective_mod B ha (squareCube_of_swan hs)
  exact completion_of_surjective B w hw v hv hd hs'

/-- A mixed-characteristic case of Problem 20 with split algebra and
principal pairs (f,p) in the ring of power-bounded elements. -/
theorem perfectoid_of_principal_pairs
    (ha : ∀ f : powerBoundedSubring A, (Ideal.span {f, (p : powerBoundedSubring A)}).IsPrincipal)
    (hs : SwanSeminormal B) (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    letI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_injective B.val Subtype.val_injective
    PerfectoidCompletion B w p hw :=
  perfectoid_of_approximation p B (approximation_of_principal_pairs hp.out.ne_zero ha) hs w hw

end ScottishTwenty.Split
