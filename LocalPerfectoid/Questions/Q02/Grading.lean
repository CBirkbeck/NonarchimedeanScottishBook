module

public import LocalPerfectoid.Questions.Q02.Generation

/-!
# Closed homogeneous pieces of the overlap

Take closed spans, one torus coordinate at a time. We only need
multiplicativity and vanishing of the chosen coefficient away from
weight zero. No decomposition of infinite sums is required.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Toric
open LocalPerfectoid.Sparse Carry

variable {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
    {e : GaussMap K M F} {p : ℕ} [Fact p.Prime]

attribute [local instance] alg

def piece (e : GaussMap K M F) (p j : ℕ) (q : ℚ) : Submodule K (D e p) :=
  (Submodule.span K {x | ∃ i : circle p, i.val.2.2 j = q ∧ z e p i = x}).topologicalClosure

variable {j : ℕ} {q r : ℚ}

omit [Fact p.Prime] in
theorem piece_z (i : circle p) (h : i.val.2.2 j = q) : z e p i ∈ piece e p j q :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, h, rfl⟩)

omit [Fact p.Prime] in
theorem piece_one (e : GaussMap K M F) (p j : ℕ) : (1 : D e p) ∈ piece e p j 0 :=
  mono_zero e p ▸ piece_z (e := e) (0 : circle p) (j := j) (q := 0) rfl

omit [Fact p.Prime] in
theorem piece_mul {x y : D e p} (hx : x ∈ piece e p j q) (hy : y ∈ piece e p j r) :
    x * y ∈ piece e p j (q + r) := by
  let L := piece e p j (q + r)
  have hc : IsClosed (L : Set (D e p)) := Submodule.isClosed_topologicalClosure _
  refine closure_minimal (t := {a | a * y ∈ L}) ?_
    (hc.preimage (continuous_id.mul continuous_const)) hx
  intro a ha
  refine closure_minimal (t := {b | a * b ∈ L}) ?_
    (hc.preimage (continuous_const.mul continuous_id)) hy
  intro b hb
  refine Submodule.span_induction₂ (p := fun a b _ _ ↦ a * b ∈ L)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    rw [← mono_add]
    exact piece_z _ (congrArg₂ (· + ·) hu hv)
  · intros; rw [zero_mul]; exact L.zero_mem
  · intros; rw [mul_zero]; exact L.zero_mem
  · intro a b c _ _ _ ha hb
    rw [add_mul]; exact L.add_mem ha hb
  · intro a b c _ _ _ ha hb
    rw [mul_add]; exact L.add_mem ha hb
  · intro k a b _ _ ha
    rw [smul_mul_assoc]; exact L.smul_mem k ha
  · intro k a b _ _ ha
    rw [mul_smul_comm]; exact L.smul_mem k ha

def neutral (e : GaussMap K M F) (p j : ℕ) : Subring (D e p) where
  carrier := piece e p j 0
  zero_mem' := (piece e p j 0).zero_mem
  add_mem' := (piece e p j 0).add_mem
  neg_mem' := (piece e p j 0).neg_mem
  one_mem' := piece_one e p j
  mul_mem' := by
    intro a b ha hb
    have h := piece_mul (e := e) (p := p) (j := j) (q := 0) (r := 0) ha hb
    rw [zero_add] at h
    exact h

omit [Fact p.Prime] in
theorem closed_neutral (e : GaussMap K M F) (p j : ℕ) :
    IsClosed (neutral e p j : Set (D e p)) := Submodule.isClosed_topologicalClosure _

variable [CompleteSpace K]

abbrev detect (e : GaussMap K M F) (p : ℕ) [Fact p.Prime] : D e p →+ K :=
  (read e (circle p) (target p).val).toLinearMap.toAddMonoidHom

theorem piece_vanish {x : D e p} (hx : x ∈ piece e p j q) (hq : q ≠ 0) :
    detect e p x = 0 := by
  let f := read e (circle p) (target p).val
  suffices h : piece e p j q ≤ f.ker from h hx
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) f.isClosed_ker
  rintro _ ⟨i, hi, rfl⟩
  change read e (circle p) (target p).val (monomial e (circle p) i) = 0
  rw [read_monomial, ite_eq_right]
  intro h
  apply (hq _).elim
  rw [← hi, h]
  change ((p : ℚ)⁻¹ • ((p : ℚ)⁻¹ • (0 : ℕ →₀ ℚ))) j = 0
  rw [smul_zero, smul_zero]; rfl

def grading (e : GaussMap K M F) (p : ℕ) [Fact p.Prime] (j n : ℕ) :
    Weight (detect e p) where
  hom k x := x ∈ piece e p j ((k : ℚ) * ((p : ℚ) ^ n)⁻¹)
  one := by simpa using piece_one e p j
  neg := fun hx ↦ (piece _ _ _ _).neg_mem hx
  mul := by
    intro k l x y hx hy
    rw [Int.cast_add, add_mul]
    exact piece_mul hx hy
  vanish := by
    intro k x hx hk
    exact piece_vanish hx (mul_ne_zero (Int.cast_ne_zero.mpr hk)
      (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))))

end ScottishBook.Question02.Toric
end
end
