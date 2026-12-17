module
public import LocalPerfectoid.Questions.Q20.Applications

/-! # Algebraic almost-lifting of integral elements across arbitrary reduced images -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Descent
open TauCeti TauCeti.Huber TauCeti.Perfectoid Collision Filter Topology

variable {p : ℕ} [hp : Fact p.Prime] {P R : Type} [CommRing P] [CommRing R] [IsReduced R]
    [UniformSpace P] [IsUniformAddGroup P] [IsTopologicalRing P] [IsTateRing P]
    [CompleteSpace P] [T2Space P] [IsPerfectoidTateRing p P] (f : P →+* R)
local notation "S" => powerBoundedSubring P

include p in
/-- A p-th root in the image of P of an element of the image of P°
can be lifted to P°. No topology on the target is used. -/
theorem lift_root {x : P} (hx : ∃ y ∈ S, f y = f x ^ p) : ∃ z ∈ S, f z = f x := by
  obtain ⟨D, hS, _, hd, hf⟩ := rootLattice_of_power_approximation (perfectoid_approximation p P)
  rw [← hS] at hx ⊢
  obtain ⟨y, hy, he⟩ := hx
  have hker : (RingHom.ker f).IsRadical := by
    intro a ha
    obtain ⟨m, hm⟩ := ha
    rw [RingHom.mem_ker, map_pow] at hm
    exact RingHom.mem_ker.mpr (IsReduced.eq_zero _ ⟨m, hm⟩)
  obtain ⟨m, hm⟩ := (hd.scale x).exists
  have h : ∃ a ∈ D.S, f a = f (D.t ^ m * x) := ⟨_, hm, rfl⟩
  clear hm
  induction m with
  | zero => simpa only [pow_zero, one_mul] using h
  | succ m ih =>
    apply ih
    obtain ⟨a, ha, hfa⟩ := h
    let b := (D.t ^ m) ^ p * y
    have hb : b ∈ D.S := D.S.mul_mem (D.S.pow_mem (D.S.pow_mem D.ht _) _) hy
    have hker' : a ^ p - D.t ^ p * b ∈ RingHom.ker f := by
      rw [RingHom.mem_ker, map_sub, sub_eq_zero, map_pow, hfa, pow_succ', map_mul, map_mul,
        mul_pow, mul_pow, map_mul, map_pow]
      simp only [b, map_mul, map_pow, he, mul_assoc]
    obtain ⟨u, hu, hu', hu''⟩ := hf.lifts hker _
      (D.S.sub_mem (D.S.pow_mem ha _) (D.S.mul_mem (D.S.pow_mem D.ht _) hb)) hker'
    have hn : D.E p (a ^ p - u ^ p) :=
      RootLattice.E.trans ⟨b, hb, sub_sub_cancel _ _⟩
        (hu''.down (Nat.le_mul_of_pos_right _ hp.out.pos))
    have ht : D.E 1 (a - u) := by
      apply RootLattice.E.pow_root
      rw [one_mul]
      simpa only [sub_sub_cancel] using hn.sub
        ((RootLattice.frob_sub ha hu).down (Nat.le_mul_of_pos_right _ hp.out.pos))
    obtain ⟨z, hz, hz'⟩ := ht
    refine ⟨z, hz, (D.unit.map f).mul_right_inj.mp ?_⟩
    rw [pow_one] at hz'
    rw [← map_mul, ← map_mul, ← mul_assoc, ← pow_succ', ← hfa]
    rw [← hz', map_sub, RingHom.mem_ker.mp hu', sub_zero]

omit [IsReduced R] [IsUniformAddGroup P] [CompleteSpace P] [T2Space P]
  [IsPerfectoidTateRing p P] hp in
lemma lift_powers {x : P} (hx : (f.comp (S).subtype).IsIntegralElem (f x))
    (v : P) (hv : IsPseudoUniformizer v) :
    ∃ N : ℕ, ∀ m : ℕ, ∃ y ∈ S, f y = f (v ^ N * x ^ m) := by
  let := (f.comp (S).subtype).toAlgebra
  obtain ⟨T, hT⟩ := (show IsIntegral S (f x) from hx).fg_adjoin_singleton
  let V : Subalgebra S R := {
    f.range with algebraMap_mem' := fun a ↦ ⟨a.val, rfl⟩ }
  have hV : Algebra.adjoin S ({f x} : Set R) ≤ V :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨x, rfl⟩)
  have h (a : R) (ha : a ∈ T) : ∀ᶠ n : ℕ in atTop, ∃ y ∈ S, f y = f v ^ n * a := by
    obtain ⟨z, rfl⟩ := hV <| show a ∈ (Algebra.adjoin S {f x}).toSubmodule from
      hT ▸ (Submodule.subset_span (R := S) (s := (T : Set R)) ha)
    have ht : Tendsto (fun n : ℕ ↦ v ^ n * z) atTop (𝓝 0) := by
      simpa only [zero_mul] using hv.isTopologicallyNilpotent.mul
        (tendsto_const_nhds (x := z))
    filter_upwards [ht.eventually ((isOpen_powerBoundedSubring P).mem_nhds (S).zero_mem)] with n hn
    exact ⟨_, hn, by rw [map_mul, map_pow]⟩
  obtain ⟨n, hn⟩ := (T.eventually_all.mpr h).exists
  refine ⟨n, fun m ↦ ?_⟩
  rw [map_mul, map_pow, map_pow]
  have hpow : (f x) ^ m ∈ Submodule.span S (T : Set R) := by
    rw [hT]
    exact (Algebra.adjoin S {f x}).pow_mem (Algebra.subset_adjoin rfl) m
  generalize f x ^ m = a at hpow ⊢
  induction hpow using Submodule.span_induction with
  | mem a ha => exact hn a ha
  | zero => exact ⟨0, (S).zero_mem, by rw [map_zero, mul_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨z, hz, he⟩ := ha
    obtain ⟨w, hw, he'⟩ := hb
    exact ⟨_, (S).add_mem hz hw, by rw [map_add, he, he', mul_add]⟩
  | smul c a _ ha =>
    obtain ⟨z, hz, he⟩ := ha
    refine ⟨_, (S).mul_mem c.property hz, ?_⟩
    change f (c.val * z) = f v ^ n * (f c.val * a)
    rw [map_mul, he, mul_left_comm]

include p in
/-- Integral values of P in a reduced image lift into P° after
multiplication by any prescribed pseudo-uniformizer of P. -/
theorem lift_integral {x : P} (hx : (f.comp (S).subtype).IsIntegralElem (f x))
    {v : P} (hv : IsPseudoUniformizer v) (hv' : v ∈ S) :
    ∃ y ∈ S, f y = f (v * x) := by
  obtain ⟨N, hN⟩ := lift_powers f hx v hv
  have hN' : N ≤ p ^ N := le_trans (Nat.le_of_lt (Nat.lt_two_pow_self))
    (Nat.pow_le_pow_left hp.out.two_le N)
  obtain ⟨a, ha, he⟩ := hN (p ^ N)
  have h : ∃ z ∈ S, f z = f (v * x) ^ (p ^ N) := by
    refine ⟨_, (S).mul_mem ((S).pow_mem hv' (p ^ N - N)) ha, ?_⟩
    rw [map_mul, he, ← map_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hN', ← mul_pow, map_pow]
  clear hN hN' he
  induction N with
  | zero => simpa only [pow_zero, pow_one] using h
  | succ n ih =>
    rw [pow_succ, pow_mul, ← map_pow] at h
    exact ih (by rw [← map_pow]; exact lift_root f h)

end ScottishTwenty.Descent
end
