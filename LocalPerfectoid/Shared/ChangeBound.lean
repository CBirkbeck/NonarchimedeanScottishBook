module
public import LocalPerfectoid.Shared.ManyFractions
public import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries

/-! # Changing rational inequalities by small relative errors

The forward estimate on x−y is initially known only when x is bounded by
the test unit b. Starting from a sufficiently large bound b/πⁿ, improve
it one power at a time. This makes the estimate symmetric even when
the target ring is not uniform.
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook.Step
open TauCeti.Huber TauCeti.Perfectoid LocalPerfectoid.Sparse Topology Filter
variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
   [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]

private theorem bounded_geom {z : B} (h : IsTopologicallyNilpotent z) :
    IsPowerBounded (↑h.isUnit_one_sub.unit⁻¹ : B) := by
  let u := h.isUnit_one_sub
  have he := h.mul_const (↑u.unit⁻¹ : B)
  rw [zero_mul] at he
  obtain ⟨n,hn⟩ := (he.eventually_mem
    ((isOpen_powerBoundedSubring _).mem_nhds (zero_mem _))).exists
  let s := ∑ i ∈ Finset.range n, z ^ i
  have hs : IsPowerBounded s := mem_powerBoundedSubring.mp
    (Subring.sum_mem _ (fun i _ => mem_powerBoundedSubring.mpr
      ((IsPowerBounded.of_isTopologicallyNilpotent h).pow i)))
  have eq : s + z^n * (↑u.unit⁻¹ : B) = ↑u.unit⁻¹ := by
    apply u.mul_left_cancel
    rw [mul_add,show (1-z)*s = _ from mul_neg_geom_sum z n, mul_left_comm,
      u.mul_val_inv,mul_one,sub_add_cancel]
  exact eq ▸ (hs.add (mem_powerBoundedSubring.mp hn))

variable {x y t : B} {π : Bˣ}

/-- A relative estimate tested on arbitrary units. -/
def Close (π : Bˣ) (t x y : B) : Prop :=
  ∀ b : Bˣ, IsPowerBounded (x * ↑b⁻¹) → IsPowerBounded (t * ↑b⁻¹) →
    IsPowerBounded ((x-y) * ↑b⁻¹ * ↑π⁻¹)

omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] in
theorem Close.bound (h : Close π t x y) (hp : IsTopologicallyNilpotent (π:B))
    (b : Bˣ) (hx : IsPowerBounded (x * ↑b⁻¹)) (ht : IsPowerBounded (t * ↑b⁻¹)) :
    IsPowerBounded (y * ↑b⁻¹) := by
  have H := (h b hx ht).mul (IsPowerBounded.of_isTopologicallyNilpotent hp)
  rw [mul_assoc _ (↑π⁻¹ : B), Units.inv_mul,mul_one,sub_mul] at H
  simpa using H.neg.add hx

omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] in
theorem Close.symm (h : Close π t x y) (hp : IsTopologicallyNilpotent (π:B)) :
    Close π t y x := by
  intro b hy ht
  have ha := hp.mul_const (x * ↑b⁻¹)
  rw [zero_mul] at ha
  obtain ⟨n,hn⟩ := (ha.eventually_mem
    ((isOpen_powerBoundedSubring _).mem_nhds (zero_mem _))).exists
  have hx : IsPowerBounded (x * ↑b⁻¹) := by
    have H : IsPowerBounded ((π:B)^n * (x * ↑b⁻¹)) := mem_powerBoundedSubring.mp hn
    clear hn
    induction n with
    | zero => simpa using H
    | succ n ih =>
      apply ih
      have hpow := (IsPowerBounded.of_isTopologicallyNilpotent hp).pow (n+1)
      have h1 (a : B) : a * ↑(b * (π⁻¹)^(n+1))⁻¹ = (π:B)^(n+1) * (a * ↑b⁻¹) := by
        simp only [mul_inv_rev,← inv_pow, inv_inv, Units.val_mul, Units.val_pow_eq_pow_val]
        ring
      have G := h (b * (π⁻¹)^(n+1)) (by rw [h1]; exact H) (by rw [h1]; exact hpow.mul ht)
      rw [h1, pow_succ, mul_assoc, mul_assoc, mul_comm (π:B), mul_assoc, Units.inv_mul,
        mul_one,sub_mul,mul_sub] at G
      simpa using G.add (((IsPowerBounded.of_isTopologicallyNilpotent hp).pow n).mul hy)
  simpa only [← neg_mul, neg_sub] using (h b hx ht).neg

theorem Close.unit (h : Close π t x y) (hp : IsTopologicallyNilpotent (π:B))
    (hx : IsUnit x) (ht : IsPowerBounded (t * ↑hx.unit⁻¹)) :
    ∃ hy : IsUnit y, IsPowerBounded (x * ↑hy.unit⁻¹) := by
  have H := (h hx.unit (by rw [hx.mul_val_inv]; exact isPowerBounded_one) ht)
    |>.isTopologicallyNilpotent_mul hp
  rw [mul_assoc _ (↑π⁻¹ : B),Units.inv_mul,mul_one] at H
  have eq : 1 - (x-y)*↑hx.unit⁻¹ = y*↑hx.unit⁻¹ := by rw [sub_mul,hx.mul_val_inv,sub_sub_cancel]
  have hu := H.isUnit_one_sub
  rw [eq] at hu
  have hy : IsUnit y := isUnit_of_mul_isUnit_left hu
  refine ⟨hy,?_⟩
  convert bounded_geom H using 1
  apply H.isUnit_one_sub.mul_left_cancel
  rw [H.isUnit_one_sub.mul_val_inv,eq,mul_assoc,← mul_assoc (↑hx.unit⁻¹ : B),
    hx.val_inv_mul,one_mul,hy.mul_val_inv]

end LocalPerfectoid.ScottishBook.Step
