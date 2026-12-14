module

public import LocalPerfectoid.Questions.Q35.GluedDiscPoints

/-!
# A uniform ring of bounded pairs of polynomial discs

The two discs in factor `i` agree at the points of `S i`. We take the product of
the integral subrings first, then invert the single scalar π. The resulting
topology uses a common denominator for all pairs.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Obstruction.GluedDisc.Data
open TauCeti.Huber Polynomial
open scoped Pointwise Topology

variable {K : Type} [NontriviallyNormedField K] (d : Data K)

abbrev Family (K : Type) [NontriviallyNormedField K] := ℕ → Bool → K[X]

/-- Pairs which agree at the gluing points and are bounded by one on each disc. -/
def integral : Subring (Family K) where
  carrier := {z | (∀ i, ∀ a ∈ d.S i, (z i false).eval a = (z i true).eval a) ∧
    ∀ i b v, DiscVal v → v (z i b) ≤ 1}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ h => h.zero.le.trans zero_le_one⟩
  one_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ h => h.one.le⟩
  mul_mem' := by
    rintro x y ⟨hx,bx⟩ ⟨hy,by'⟩
    constructor
    · intro i a ha
      simp only [Pi.mul_apply, eval_mul, hx i a ha, hy i a ha]
    · intro i b v h
      rw [Pi.mul_apply, Pi.mul_apply, h.mul]
      exact (mul_le_of_le_one_left (h.nonneg _) (bx _ _ _ h)).trans (by' _ _ _ h)
  neg_mem' := by
    rintro x ⟨hx,bx⟩
    constructor
    · intro i a ha
      simp only [Pi.neg_apply, eval_neg, hx i a ha]
    · intro i b v h
      rw [Pi.neg_apply, Pi.neg_apply, ← zero_sub]
      exact (h.sub _ _).trans (max_le (h.zero.le.trans zero_le_one) (bx _ _ _ h))
  add_mem' := by
    rintro x y ⟨hx,bx⟩ ⟨hy,by'⟩
    constructor
    · intro i a ha
      simp only [Pi.add_apply, eval_add, hx i a ha, hy i a ha]
    · intro i b v h
      rw [Pi.add_apply, Pi.add_apply, ← sub_neg_eq_add]
      refine (h.sub _ _).trans (max_le (bx _ _ _ h) ?_)
      rw [← zero_sub]
      exact (h.sub _ _).trans (max_le (h.zero.le.trans zero_le_one) (by' _ _ _ h))

def scalar : Family K := fun _ _ => C d.π

theorem scalar_mem : d.scalar ∈ d.integral :=
  ⟨fun _ _ _ => rfl, fun _ _ _ hv => (hv.c d.π).le.trans d.small.le⟩

/-- A bounded product of pairs of polynomial discs with prescribed gluing. -/
def A : Subring (Family K) where
  carrier := {z | ∃ n : ℕ, z * d.scalar ^ n ∈ d.integral}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro x ⟨n,h⟩
    exact ⟨n, by rw [neg_mul]; exact neg_mem h⟩
  add_mem' := by
    rintro x y ⟨n,hx⟩ ⟨m,hy⟩
    refine ⟨n+m, ?_⟩
    rw [add_mul, pow_add, ← mul_assoc, mul_comm (d.scalar ^ n), ← mul_assoc]
    exact add_mem (mul_mem hx (pow_mem d.scalar_mem _)) (mul_mem hy (pow_mem d.scalar_mem _))
  mul_mem' := by
    rintro x y ⟨n,hx⟩ ⟨m,hy⟩
    refine ⟨n+m, ?_⟩
    rw [pow_add, mul_mul_mul_comm]
    exact mul_mem hx hy

def ofIntegral (z : Family K) (hz : z ∈ d.integral) : d.A :=
  ⟨z, 0, by simpa using hz⟩

theorem nonzero : d.π ≠ 0 := norm_pos_iff.mp d.pos

def u : d.Aˣ where
  val := d.ofIntegral d.scalar d.scalar_mem
  inv := ⟨fun _ _ => C d.π⁻¹, 1, by
    convert d.integral.one_mem using 1
    funext i b
    simp [scalar, ← map_mul, d.nonzero]⟩
  val_inv := by
    apply Subtype.ext
    funext i b
    simp [ofIntegral, scalar, ← map_mul, d.nonzero]
  inv_val := by
    apply Subtype.ext
    funext i b
    simp [ofIntegral, scalar, ← map_mul, d.nonzero]

def w : d.A := d.ofIntegral (fun _ _ => X)
  ⟨fun _ _ _ => rfl, fun _ _ _ hv => hv.x⟩

def L : Subring d.A := d.integral.comap d.A.subtype

def p : d.L := ⟨d.u, d.scalar_mem⟩

instance : IsLocalization.Away d.p d.A := by
  apply IsLocalization.Away.mk d.p d.u.isUnit
  · intro x
    obtain ⟨n, hn⟩ := x.property
    exact ⟨n, ⟨x * (d.u : d.A)^n, hn⟩, rfl⟩
  · intro a b h
    exact ⟨0, by rw [show a = b from Subtype.ext h]⟩

scoped instance (priority := 1100) : UniformSpace d.A :=
  awayUniformSpace d.p d.A

scoped instance (priority := 1100) : TopologicalSpace d.A :=
  (awayUniformSpace d.p d.A).toTopologicalSpace

scoped instance : IsUniformAddGroup d.A :=
  isUniformAddGroup_awayUniformSpace (π := d.p)

scoped instance : IsTopologicalRing d.A :=
  isTopologicalRing_awayTopology (π := d.p)

scoped instance : IsTateRing d.A :=
  isTateRing_of_hasBasis (hasBasis_nhds_zero_awayTopology (π := d.p))

theorem u_topNil : IsTopologicallyNilpotent (d.u : d.A) :=
  (isPseudoUniformizer_algebraMap_of_hasBasis
    (hasBasis_nhds_zero_awayTopology (π := d.p) (A := d.A))).isTopologicallyNilpotent

theorem L_bounded : IsBounded (d.L : Set d.A) :=
  isBounded_subring_of_hasBasis (hasBasis_nhds_zero_awayTopology (π := d.p))

theorem L_open : IsOpen (d.L : Set d.A) :=
  isOpen_subring_of_hasBasis (hasBasis_nhds_zero_awayTopology (π := d.p))

def coord (i : ℕ) (b : Bool) : d.A →+* K[X] :=
  (Pi.evalRingHom (fun _ : Bool => K[X]) b).comp ((Pi.evalRingHom _ i).comp d.A.subtype)

@[simp] theorem coord_u (i : ℕ) (b : Bool) : d.coord i b d.u = C d.π := rfl
@[simp] theorem coord_w (i : ℕ) (b : Bool) : d.coord i b d.w = X := rfl

end LocalPerfectoid.ScottishBook.Obstruction.GluedDisc.Data
