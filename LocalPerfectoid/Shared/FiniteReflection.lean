module

public import LocalPerfectoid.Shared.FinitePower
import Mathlib.LinearAlgebra.SModEq.Pow
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Quotient
public import TauCeti.RingTheory.Perfectoid.UniformTilt.Tate
public import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Existence

/-!
# Reflection of finiteness by tilting

Lift the unit ball in the untilt modulo p by sharp. A common denominator
clears the coefficients of all these lifts in fixed generators of the tilt.
At one sufficiently high Frobenius level we approximate sharp of a sum by a power
of the coordinate sum to precision better than the denominator.
-/

public section
open Filter Topology TauCeti.Huber TauCeti.Perfectoid
namespace LocalPerfectoid.ScottishBook

universe u v w

section Lifting
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
  [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
  [Algebra A B] [ContinuousSMul A B] [CompleteSpace A] [T2Space B]
  [IsUniform A] [CompleteSpace B]

theorem integralLiftPow {π : A} (hπ : IsPseudoUniformizer π) (h : Module.Finite A B)
    {I : Type w} (y : I → B) (hy : IsBounded (Set.range y)) :
    ∃ (N : ℕ) (n : ℕ) (g : Fin n → B) (a : I → Fin n → A),
      (∀ j, g j ∈ powerBoundedSubring B) ∧
      (∀ i j, a i j ∈ powerBoundedSubring A) ∧
      ∀ i, Fintype.linearCombination A g (a i) = π ^ N • y i := by
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin (R := A) (M := B)
  obtain ⟨a,ha,he⟩ := bounded_lift_of_span g hg y hy
  have hπ' := IsPseudoUniformizer.map (continuous_algebraMap A B) hπ
  obtain ⟨r,hr⟩ := (isBounded_iUnion ha).exists_pow_mul_subset hπ.isTopologicallyNilpotent
    ((isOpen_powerBoundedSubring A).mem_nhds (powerBoundedSubring A).zero_mem)
  obtain ⟨s,hs⟩ := (isBounded_finite (Set.finite_range g)).exists_pow_mul_subset
    hπ'.isTopologicallyNilpotent
    ((isOpen_powerBoundedSubring B).mem_nhds (powerBoundedSubring B).zero_mem)
  refine ⟨r+s, n, fun j ↦ π ^ s • g j,
    fun i j ↦ π ^ r * a i j, ?_, ?_, ?_⟩
  · intro j
    change π ^ s • g j ∈ _
    rw [Algebra.smul_def, map_pow]
    exact hs (Set.mul_mem_mul rfl (Set.mem_range_self _))
  · intro i j
    exact hr (Set.mul_mem_mul rfl (Set.mem_iUnion.mpr ⟨j, Set.mem_range_self i⟩))
  · intro i
    rw [pow_add]
    rw [← he i, Fintype.linearCombination_apply, Fintype.linearCombination_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [mul_smul, mul_smul, smul_comm (a i j)]

theorem integralLift (h : Module.Finite A B)
    {I : Type w} (y : I → B) (hy : IsBounded (Set.range y)) :
    ∃ (c : Aˣ) (n : ℕ) (g : Fin n → B) (a : I → Fin n → A),
      (∀ j, g j ∈ powerBoundedSubring B) ∧
      (∀ i j, a i j ∈ powerBoundedSubring A) ∧
      ∀ i, Fintype.linearCombination A g (a i) = (c : A) • y i := by
  obtain ⟨π,hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨N,n,g,a,hg,ha,he⟩ := integralLiftPow hπ h y hy
  exact ⟨(hπ.isUnit.pow N).unit,n,g,a,hg,ha,he⟩

end Lifting

section Sharp
open TauCeti.Perfectoid.uniformTilt
variable {p : ℕ} [hp : Fact p.Prime] {B : Type v} [CommRing B]
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
  [CompleteSpace B] [T2Space B] [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))]

/-- The sharp of a sum modulo p to any precision, using one fixed coordinate. -/
theorem sharp_sum_approx {n : ℕ} (x : Fin n → uniformTilt p B)
    (hx : ∀ j, x j ∈ plusSubring p (isRingOfIntegralElements_powerBoundedSubring B))
    (m : ℕ) :
    ∃ r : powerBoundedSubring B, coeff p B 0 (∑ j, x j) -
      (∑ j, coeff p B m (x j)) ^ (p ^ m) = (p : B) ^ (m+1) * r := by
  let J := Ideal.span {(p : powerBoundedSubring B)}
  let H := isRingOfIntegralElements_powerBoundedSubring B
  let β : plusSubring p H → powerBoundedSubring B :=
    fun z ↦ ⟨coeff p B m z.val, mem_plusSubring_iff.mp z.property m⟩
  let z : Fin n → plusSubring p H := fun j ↦ ⟨x j,hx j⟩
  have hsum (s : Finset (Fin n)) : β (∑ j ∈ s, z j) ≡ ∑ j ∈ s, β (z j) [SMOD J] := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : β 0 = 0 := Subtype.ext (coeff_zero m)
      rw [Finset.sum_empty, Finset.sum_empty, h0]
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      refine SModEq.trans ?_ ((SModEq.refl (β (z j))).add ih)
      rw [SModEq.sub_mem, ← sub_sub]
      exact coeff_add_sub_mem_span H (z j) (∑ k ∈ s, z k) m
  have h := SModEq.pow_pow_add_one (p := p) (Ideal.mem_span_singleton_self _)
    (hsum Finset.univ) m
  rw [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
  obtain ⟨r,hr⟩ := h
  refine ⟨r, ?_⟩
  have he : coeff p B m (∑ j, x j) ^ (p ^ m) = coeff p B 0 (∑ j, x j) := by
    simpa only [zero_add] using coeff_pow_p_pow (∑ j, x j) 0 m
  rw [← he]
  have hz : ((∑ j, z j : plusSubring p H) : uniformTilt p B) = ∑ j, x j :=
    map_sum (plusSubring p H).subtype z Finset.univ
  simpa only [β, map_sub, map_pow, map_sum, map_mul, map_natCast, Subring.subtype_apply,
    hz, show ∀ i, (z i : uniformTilt p B) = x i from fun i ↦ rfl] using congrArg (powerBoundedSubring B).subtype hr

theorem exists_sharp_mod_p [IsPerfectoidTateRing p B] (b : powerBoundedSubring B) :
    ∃ x : plusSubring p (isRingOfIntegralElements_powerBoundedSubring B),
      ∃ r : powerBoundedSubring B, (b : B) - coeff p B 0 x.val = (p : B) * r := by
  let J := Ideal.span {(p : powerBoundedSubring B)}
  obtain ⟨x,hx⟩ := sharpQuot_surjective (p := p) J (Ideal.mem_span_singleton_self _)
    (Ideal.Quotient.mk _ b)
  rw [sharpQuot_apply] at hx
  obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hx.symm)
  refine ⟨x,r,?_⟩
  simpa only [map_sub, map_mul, map_natCast, Subring.subtype_apply, coe_plusSharp] using
    congrArg (powerBoundedSubring B).subtype hr
end Sharp

section Main
open TauCeti.Perfectoid.uniformTilt
variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
  [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
  [CompleteSpace A] [T2Space A]
  [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
  [CompleteSpace B] [T2Space B]

/-- Finiteness of the tilted map implies finiteness of the original continuous ring map.
The proof works in mixed characteristic without any specified perfectoid ground field. -/
theorem problem22_reflect (p : ℕ) [hp : Fact p.Prime]
    [IsPerfectoidTateRing p A] [IsPerfectoidTateRing p B] (f : A →+* B) (hf : Continuous f) :
    letI := IsPerfectoidTateRing.isUniform p (R := A)
    letI := IsPerfectoidTateRing.isUniform p (R := B)
    letI : Fact (IsTopologicallyNilpotent (p : A)) :=
      ⟨IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p⟩
    letI : Fact (IsTopologicallyNilpotent (p : B)) :=
      ⟨IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p⟩
    (uniformTilt.map (p := p) f hf).Finite → f.Finite := by
  have := IsPerfectoidTateRing.isUniform p (R := A)
  have := IsPerfectoidTateRing.isUniform p (R := B)
  have : Fact (IsTopologicallyNilpotent (p : A)) :=
    ⟨IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p⟩
  have hpn : Fact (IsTopologicallyNilpotent (p : B)) :=
    ⟨IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p⟩
  let F := uniformTilt.map (p := p) f hf
  have hF : Continuous F := continuous_map f hf
  obtain ⟨π⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  let ϖ := uniformTilt.mk π.root π.root_succ_pow
  have hπ : IsPseudoUniformizer (coeff p A 0 ϖ) := by
    rw [show coeff p A 0 ϖ = π.root 0 from coeff_mk _ _ _]
    exact π.isPseudoUniformizer_root_zero
  have hπ' : IsPseudoUniformizer (coeff p B 0 (F ϖ)) := by
    rw [coeff_map]
    exact hπ.map hf
  let := isTateRing_of_sharp hπ
  let := isTateRing_of_sharp hπ'
  let := isPerfectoidTateRing_of_sharp hπ
  let := IsPerfectoidTateRing.isUniform p (R := uniformTilt p A)
  let := F.toAlgebra
  let := continuousSMul_of_algebraMap (uniformTilt p A) (uniformTilt p B) hF
  let := f.toAlgebra
  let := continuousSMul_of_algebraMap A B hf
  intro h
  change Module.Finite (uniformTilt p A) (uniformTilt p B) at h
  change Module.Finite A B
  choose x r hr using (exists_sharp_mod_p (p := p) (B := B))
  have hx : IsBounded (Set.range (fun b ↦ (x b).val)) :=
    (isBounded_plusSubring (p := p) (isRingOfIntegralElements_powerBoundedSubring B)).subset
      (Set.range_subset_iff.mpr fun b ↦ (x b).property)
  obtain ⟨c,n,g,a,hg,ha,he⟩ := integralLift h _ hx
  let d := coeff p A 0 (↑c⁻¹)
  obtain ⟨m,hm⟩ := (isBounded_singleton (f d)).exists_pow_mul_subset hpn.out
    ((isOpen_powerBoundedSubring B).mem_nhds (powerBoundedSubring B).zero_mem)
  have hd : (p : B)^m * f d ∈ powerBoundedSubring B := hm (Set.mul_mem_mul rfl rfl)
  let α := fun b j ↦ coeff p A m (a b j)
  let γ := fun j ↦ coeff p B m (g j)
  have hα (j) : IsBounded (Set.range (fun b ↦ α b j)) := by
    refine IsUniform.isBounded_powerBoundedSubring.subset (Set.range_subset_iff.mpr fun b ↦ ?_)
    exact mem_plusSubring_iff.mp (powerBoundedSubring_le_plusSubring (ha b j)) m
  obtain ⟨N,G,C,hC,hGe⟩ := finitePower γ α hα (p ^ m) d
  refine finite_of_unitBall_approx π.isPseudoUniformizer_root_zero G C hC ?_
  intro b
  let z : Fin n → uniformTilt p B := fun j ↦ F (a b j) * g j
  have hz (j) : z j ∈ plusSubring p (isRingOfIntegralElements_powerBoundedSubring B) := by
    refine powerBoundedSubring_le_plusSubring (mul_mem ?_ (hg j))
    exact mem_powerBoundedSubring.mpr <| IsPowerBounded.map_of_isPseudoUniformizer (isPseudoUniformizer_iff_coeff_zero.mpr hπ)
      hF.continuousAt (mem_powerBoundedSubring.mp (ha b j))
  obtain ⟨w,hw⟩ := sharp_sum_approx z hz m
  have hs : ∑ j, z j = F c * (x b).val := by
    have h' := he b
    rw [Fintype.linearCombination_apply] at h'
    simp only [Algebra.smul_def] at h'
    exact h'
  have hs' : ∑ j, coeff p B m (z j) = Fintype.linearCombination A γ (α b) := by
    rw [Fintype.linearCombination_apply]
    simp only [z,F, map_mul, coeff_map, Algebra.smul_def, α, γ]
    rfl
  rw [hs, map_mul, coeff_map, hs'] at hw
  have hd' : (f d) * f (coeff p A 0 c) = 1 := by
    unfold d
    rw [← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
  have hpa : π.rootPB 0 ∣ (p : powerBoundedSubring A) :=
    dvd_trans (dvd_pow_self _ hp.out.ne_zero) (π.rootPB_pow_dvd 0)
  obtain ⟨u,hu⟩ := hpa
  have hu' : (p : B) = f (π.root 0) * f u := by
    have h' := congrArg (powerBoundedSubring A).subtype hu
    simp only [map_natCast, map_mul, Subring.subtype_apply, π.coe_rootPB] at h'
    rw [← map_mul, show π.root 0 * (u : A) = (p : A) from h'.symm, map_natCast]
  have hfu : f u ∈ powerBoundedSubring B :=
    mem_powerBoundedSubring.mpr <| IsPowerBounded.map_of_isPseudoUniformizer
      π.isPseudoUniformizer_root_zero hf.continuousAt (mem_powerBoundedSubring.mp u.property)
  refine ⟨⟨_, mul_mem hfu (add_mem (r b).property (mul_mem hd w.property))⟩, ?_⟩
  rw [hGe, Algebra.smul_def, Algebra.smul_def]
  change (b : B) - f d * _ =
    f (π.root 0) * (f u * ((r b : B) + ((p : B)^m * f d) * w))
  rw [← mul_assoc, ← hu']
  rw [pow_succ] at hw
  linear_combination hr b + f d * hw - coeff p B 0 (x b).val * hd'

end Main
end LocalPerfectoid.ScottishBook
