module

public import LocalPerfectoid.Questions.Q39.Cycles

/-! # The modules on both sides of the denominator comparison -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts
open IsLocalization
variable {R α β : Type*} [CommRing R] {k m n : ℕ} (f : α → R)

def regularAlt (k : ℕ) : Submodule R (Sections f k) where
  carrier := {x | Regular f x ∧ Alternating f x}
  zero_mem' := ⟨fun _ ↦ Subalgebra.zero_mem _, fun _ _ _ ↦ by simp⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨fun t ↦ Subalgebra.add_mem _ (hx.1 t) (hy.1 t), fun t u h ↦ ?_⟩
    obtain ⟨a, b⟩ := hx.2 t u h
    obtain ⟨c, d⟩ := hy.2 t u h
    simp only [Pi.add_apply, map_add, b, d, neg_add]
    exact ⟨fun e ↦ by rw [← b, ← d, a e, c e, add_zero], trivial⟩
  smul_mem' := by
    intro a x hx
    refine ⟨fun t ↦ Subalgebra.smul_mem _ (hx.1 t) a, fun t u h ↦ ?_⟩
    obtain ⟨b, c⟩ := hx.2 t u h
    constructor
    · intro e
      simp [b e]
    simp only [Pi.smul_apply, Algebra.smul_def, c, mul_neg, relabel, map_mul, Away.lift_eq]

def d (k : ℕ) : Sections f k →ₗ[R] Sections f (k + 1) where
  toFun := delta f
  map_add' := by
    intro x y
    funext t
    simp only [delta, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a x
    funext t
    simp only [delta, Pi.smul_apply, Algebra.smul_def, RingHom.id_apply, map_mul, face_map,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

def closed (k : ℕ) := regularAlt f k ⊓ LinearMap.ker (d f k)

variable [Finite α]

theorem d_mem {z : Sections f k} (hz : z ∈ regularAlt f k) :
    d f k z ∈ closed f (k + 1) := by
  refine ⟨⟨regular_delta f hz.1, ?_⟩, delta_squared f hz.1⟩
  obtain ⟨m, x, hx, rfl⟩ := (alternating_iff f z).mp hz
  change Alternating f (delta f _)
  rw [delta_fraction]
  exact alternating_fraction f m (hx.1.diff _)

def coboundary (k : ℕ) : regularAlt f k →ₗ[R] closed f (k + 1) :=
  ((d f k).comp (regularAlt f k).subtype).codRestrict (closed f (k + 1))
    (fun z ↦ d_mem f z.property)

theorem boundary_mem (z : closed f (k + 1)) :
    z ∈ LinearMap.range (coboundary f k) ↔ IsBoundary f z.val := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, y.property.1, y.property.2, rfl⟩
  rintro ⟨y, hy, ha, hd⟩
  exact ⟨⟨y, hy, ha⟩, Subtype.ext hd⟩

/-- Čech cohomology in degree k (augmented in degree zero). -/
abbrev H (k : ℕ) := closed f (k + 1) ⧸ LinearMap.range (coboundary f k)

/-- Cohomology at exponent m. -/
abbrev Level (k m : ℕ) := cycles f m (k + 1) ⧸ LinearMap.range (boundaries f m k)

def realize (k m : ℕ) : cycles f m k →ₗ[R] closed f k where
  toFun x := ⟨fraction f m x.val, by
    obtain ⟨hz, ha, hd⟩ := (cocycle_iff f _).mpr ⟨m, x.val, x.property, rfl⟩
    exact ⟨⟨hz, ha⟩, hd⟩⟩
  map_add' _ _ := Subtype.ext (by funext t; simp [fraction, mul_add])
  map_smul' c x := Subtype.ext (fraction_smul f m c x.val)

def realizeClass (k m : ℕ) : Level f k m →ₗ[R] H f k :=
  (LinearMap.range (boundaries f m k)).mapQ (LinearMap.range (coboundary f k))
    (realize f (k + 1) m) (by
      rintro _ ⟨y, rfl⟩
      apply (boundary_mem f _).mpr
      exact ⟨_, regular_fraction f y.property.2, alternating_fraction f m y.property.1,
        delta_fraction f m y.val⟩)

end ScottishThirtyNine.Charts
end
