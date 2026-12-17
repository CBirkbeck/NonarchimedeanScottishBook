module

public import LocalPerfectoid.Questions.Q39.Stable

/-! # Transfer of annihilation between open models

For integral extensions the point test is unchanged, with the same
scalar. If inclusion in one direction requires multiplication by a
pseudouniformizer, at most one extra power is needed. Both transfers
use the same argument on alternating arrays.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Change
open TauCeti TauCeti.Huber Filter Topology

variable {B α β γ δ : Type} [CommRing B] {R S : Subring B} {k m r : ℕ}

def reassoc (a : α × ((β × γ) × δ)) : ((α × β) × γ) × δ :=
  (((a.1, a.2.1.1), a.2.1.2), a.2.2)

variable (f : α → B) (h : β → B) (g : γ → B) (l : δ → B)

theorem reindex {y : Cochains B (((α × β) × γ) × δ) k}
    (hy : Layer R (combine (combine (combine f h) g) l) r y) :
    Layer R (combine f (combine (combine h g) l)) r (pull reassoc (fun _ ↦ 1) k y) := by
  refine ⟨hy.1.pullback _ _, fun t ↦ ?_⟩
  have ht := hy.2 (reassoc ∘ t)
  simp only [pull_apply, Finset.prod_const_one, one_mul, span_product, mul_assoc] at ht ⊢
  exact ht

theorem diff_reindex (y : Cochains B (((α × β) × γ) × δ) k) (r : ℕ) :
    differential (fun a ↦ combine f (combine (combine h g) l) a ^ r) k
      (pull reassoc (fun _ ↦ 1) k y) = pull reassoc (fun _ ↦ 1) (k + 1)
        (differential (fun a ↦ combine (combine (combine f h) g) l a ^ r) k y) := by
  apply differential_pull
  intro a
  simp only [combine, reassoc, mul_one, mul_assoc]

theorem product_reindex (x : Cochains B α k) (hr : m ≤ r) :
    pull reassoc (fun _ ↦ 1) k (productPull (combine (combine f h) g) l r r k
      (productPull (combine f h) g m r k (productPull f h m m k x))) =
      productPull f (combine (combine h g) l) m r k x := by
  funext t
  simp only [productPull, pull_apply, Finset.prod_const_one, one_mul, Nat.sub_self, pow_zero,
    ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [Function.comp_apply, reassoc, combine, mul_pow]
  have e (y : B) : y ^ (r - m) * y ^ m = y ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hr]
  calc
    _ = f (t i).1 ^ (r - m) * ((h (t i).2.1.1 ^ (r - m) * h (t i).2.1.1 ^ m)
        * g (t i).2.1.2 ^ r * l (t i).2.2 ^ r) := by ring
    _ = _ := by rw [e]

variable [TopologicalSpace B] [IsTopologicalRing B] {p u v w : B} {j : ℕ}

/-- Transfer an individual cycle into R, solve there, and transfer its
primitive back into S. The two new auxiliary lists and the one produced
by the test on R give a single product refinement over S. -/
theorem transfer (ho : IsOpen (R : Set B)) (hs : IsOpen (S : Set B))
    (hp : IsPseudoUniformizer p) (hu : ∀ s : S, IsIntegral R (u * s.val))
    (hv : ∀ a : R, IsIntegral S (v * a.val)) (ht : Test R w j) :
    Test S (v * (w * u)) j := by
  intro α _ _ f _ hf i m hm x hx hd
  obtain ⟨β, hb, hn, h, hh, hf', hx'⟩ := change_layer ho hp hu f hx (Nat.mul_pos (by omega) hm)
  have hd' : differential (fun a ↦ combine f h a ^ m) _
      (u • productPull f h m m (i.val + 2) x) = 0 := by
    rw [map_smul]
    unfold combine
    rw [differential_productPull f h (le_rfl), hd, map_zero, smul_zero]
  obtain ⟨γ, hc, hn', g, _, hg, r, hr, y, hy, he⟩ := ht _ hf' (unit_product hf hh) i m hm _ hx' hd'
  obtain ⟨δ, hd, hn'', l, hl, hv', hy'⟩ := change_layer hs hp hv (combine h g) hy
    (Nat.mul_pos (by omega) (hm.trans_le hr))
  refine ⟨_, inferInstance, inferInstance, combine (combine h g) l, hv',
    unit_product (unit_product hh hg) hl, r, hr, _, reindex f h g l hy', ?_⟩
  rw [diff_reindex, map_smul]
  have eq := differential_productPull (combine (combine f h) g) l (le_refl r) y
  change differential (fun a ↦ combine (combine (combine f h) g) l a ^ r) _ _ = _ at eq
  rw [eq, he]
  simp only [map_smul, product_reindex f h g l x hr, mul_smul]

theorem point_transfer {a : R} {b : S} (ho : IsOpen (R : Set B)) (hs : IsOpen (S : Set B))
    (ha : IsPseudoUniformizer (a : B)) (hb : IsPseudoUniformizer (b : B))
    (hu : ∀ s : S, IsIntegral R (u * s.val)) (hv : ∀ r : R, IsIntegral S (v * r.val))
    {x : R} {y : S} (e : (y : B) = v * ((x : B) * u)) (ht : PointTest a x j) :
    PointTest b y j := by
  rw [← test_iff hs hb, e]
  exact transfer ho hs ha hu hv ((test_iff ho ha x j).mpr ht)

theorem point_iff_integral {a : R} {b : S} (ho : IsOpen (R : Set B)) (hs : IsOpen (S : Set B))
    (ha : IsPseudoUniformizer (a : B)) (hb : IsPseudoUniformizer (b : B))
    (hu : ∀ s : S, IsIntegral R s.val) (hv : ∀ r : R, IsIntegral S r.val)
    {x : R} {y : S} (e : (x : B) = y.val) : PointTest a x j ↔ PointTest b y j := by
  have hu' (s : S) : IsIntegral R (1 * s.val) := by rw [one_mul]; exact hu s
  have hv' (r : R) : IsIntegral S (1 * r.val) := by rw [one_mul]; exact hv r
  exact ⟨point_transfer ho hs ha hb hu' hv' (by rw [one_mul, mul_one, e]),
    point_transfer hs ho hb ha hv' hu' (by rw [one_mul, mul_one, e])⟩

omit [IsTopologicalRing B] in
theorem integral_mul (ho : IsOpen (R : Set B)) (hu : IsTopologicallyNilpotent u)
    {s : B} (hs : IsPowerBounded s) : IsIntegral R (u * s) := by
  have ht : IsTopologicallyNilpotent (u * s) := by
    rw [mul_comm]; exact hs.isTopologicallyNilpotent_mul hu
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually_mem (ho.mem_nhds R.zero_mem))).exists
  exact IsIntegral.of_pow hn (isIntegral_algebraMap (R := R) (A := B) (x := ⟨_, h⟩))

/-- The exponent in a point test can be transferred to any other open
model of power-bounded elements. If the distinguished elements agree
in the ambient ring and all elements of the target are integral over
the source, this costs at most one extra power. -/
theorem point_step {a : R} {b : S} (ho : IsOpen (R : Set B)) (hs : IsOpen (S : Set B))
    (ha : IsPseudoUniformizer (a : B)) (e : (a : B) = b.val)
    (hR : ∀ ⦃x⦄, x ∈ R → IsPowerBounded x) (hi : ∀ s : S, IsIntegral R s.val)
    {n : ℕ} (ht : PointTest a (a ^ n) j) : PointTest b (b ^ (n + 1)) j := by
  have hb : IsPseudoUniformizer b.val := e ▸ ha
  intro ι hι hiι f hf i x
  exact point_transfer ho hs ha hb (j := j) (x := a ^ n) (y := b ^ (n + 1)) (u := 1) (v := b.val)
    (fun s ↦ by rw [one_mul]; exact hi s)
    (fun x ↦ integral_mul hs hb.isTopologicallyNilpotent (hR x.property))
    (by rw [mul_one, Subring.coe_pow, Subring.coe_pow, e, pow_succ']) ht f hf i x

/-- Transfer in the reverse direction, still costing at most one power. -/
theorem point_step_reverse {a : R} {b : S} (ho : IsOpen (R : Set B)) (hs : IsOpen (S : Set B))
    (ha : IsPseudoUniformizer (a : B)) (e : (a : B) = b.val)
    (hS : ∀ ⦃x⦄, x ∈ S → IsPowerBounded x) (hi : ∀ r : R, IsIntegral S r.val)
    {n : ℕ} (ht : PointTest a (a ^ n) j) : PointTest b (b ^ (n + 1)) j := by
  have hb : IsPseudoUniformizer b.val := e ▸ ha
  intro ι hι hiι f hf i x
  exact point_transfer ho hs ha hb (j := j) (x := a ^ n) (y := b ^ (n + 1)) (u := a.val) (v := 1)
    (fun x ↦ integral_mul ho ha.isTopologicallyNilpotent (hS x.property))
    (fun r ↦ by rw [one_mul]; exact hi r)
    (by rw [one_mul, Subring.coe_pow, Subring.coe_pow, e, pow_succ]) ht f hf i x

theorem exists_power {a : R} {b : S} (ho : IsOpen (R : Set B)) (hs : IsOpen (S : Set B))
    (ha : IsPseudoUniformizer (a : B)) (hb : IsPseudoUniformizer (b : B))
    (hR : ∀ ⦃x⦄, x ∈ R → IsPowerBounded x) (hS : ∀ ⦃x⦄, x ∈ S → IsPowerBounded x)
    {n : ℕ} (ht : PointTest a (a ^ n) j) : ∃ m : ℕ, PointTest b (b ^ m) j := by
  let y := ((ha.isUnit.pow n).unit⁻¹ : Bˣ).val
  have hy : y * (a : B) ^ n = 1 := (ha.isUnit.pow n).val_inv_mul
  have hl : Tendsto (fun k : ℕ ↦ (b : B) ^ k * y) atTop (𝓝 0) := by
    simpa using (hb.isTopologicallyNilpotent.mul_const y)
  obtain ⟨k, hk⟩ := (hl.eventually_mem (hs.mem_nhds S.zero_mem)).exists
  have hv : IsTopologicallyNilpotent (b.val * (b.val ^ k * y)) := by
    rw [mul_comm]; exact (hS hk).isTopologicallyNilpotent_mul hb.isTopologicallyNilpotent
  refine ⟨k + 2, point_transfer ho hs ha hb (u := b.val) (v := b.val * (b.val ^ k * y))
    (fun s ↦ integral_mul ho hb.isTopologicallyNilpotent (hS s.property))
    (fun r ↦ integral_mul hs hv (hR r.property)) ?_ ht⟩
  · rw [Subring.coe_pow, Subring.coe_pow]
    calc
      _ = (b.val * b.val ^ k) * (1 * b.val) := by rw [one_mul, pow_succ, pow_succ']
      _ = _ := by rw [← hy]; ring

/-- Independence of the abstract point test from both open subring
and pseudouniformizer. Neither model needs to be coherent or bounded. -/
theorem exists_power_iff {a : R} {b : S} (ho : IsOpen (R : Set B)) (hs : IsOpen (S : Set B))
    (ha : IsPseudoUniformizer (a : B)) (hb : IsPseudoUniformizer (b : B))
    (hR : ∀ ⦃x⦄, x ∈ R → IsPowerBounded x) (hS : ∀ ⦃x⦄, x ∈ S → IsPowerBounded x)
    (j : ℕ) :
    (∃ n : ℕ, PointTest a (a ^ n) j) ↔ ∃ m : ℕ, PointTest b (b ^ m) j :=
  ⟨fun ⟨_, ht⟩ ↦ exists_power ho hs ha hb hR hS ht,
   fun ⟨_, ht⟩ ↦ exists_power hs ho hb ha hS hR ht⟩

end ScottishThirtyNine.Charts.Change
end
