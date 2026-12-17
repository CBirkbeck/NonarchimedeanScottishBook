module

public import LocalPerfectoid.Shared.PerfectoidStable

/-! # Perfectoidness of uniform Tate rings with dense fractions -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Local

open TauCeti TauCeti.Huber TauCeti.Perfectoid LocalPerfectoid.Sparse
open LocalPerfectoid.ScottishBook.Step

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
    (f : A →+* B) (hf : Continuous f)

local notation "S" => powerBoundedSubring A
local notation "T" => powerBoundedSubring B

include hf in
/-- A fraction that is bounded only in the target still has an approximate
root. Enforce its bound on a suitable rational localization first. -/
theorem bounded_fraction_root (x : T) (a b : A) (hb : IsUnit (f b)) (hx : x.val * f b = f a) :
    ∃ z : T, (p : T) ∣ x - z ^ p := by
  classical
  obtain ⟨u, hu⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have h := (hu.map hf).isTopologicallyNilpotent.mul_const (↑hb.unit⁻¹ : B)
  rw [zero_mul] at h
  obtain ⟨n, hn⟩ := (h.eventually_mem ((isOpen_powerBoundedSubring _).mem_nhds (zero_mem _))).exists
  let c : RationalChart A := ⟨b, {u ^ n, a}, Ideal.eq_top_of_isUnit_mem _
    (Ideal.subset_span (Finset.mem_insert_self _ _)) (hu.isUnit.pow n)⟩
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  obtain ⟨g, hg, he⟩ := c.extend P f hf hb (by
    intro y hy
    change y ∈ ({u ^ n, a} : Finset A) at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · rw [map_pow]
      exact mem_powerBoundedSubring.mp hn
    · rw [← hx, mul_assoc, hb.mul_val_inv, mul_one]
      exact mem_powerBoundedSubring.mp x.property)
  have : IsPerfectoidTateRing p (c.model P) := rational p c P
  let Z := powerBoundedSubring (c.model P)
  let X : Z := ⟨_, mem_powerBoundedSubring.mpr (c.isPowerBounded_fraction P a (by simp [c]))⟩
  let G := g.restrict Z (T) fun _ hy ↦ mem_powerBoundedSubring.mpr
    ((mem_powerBoundedSubring.mp hy).map_of_isTateRing hg.continuousAt)
  have hX : G X = x := by
    apply Subtype.ext
    apply hb.mul_left_cancel
    change f b * g (c.ι P a * ↑(c.isUnit_ι P).unit⁻¹) = f b * x.val
    have he' (t : A) : g (c.ι P t) = f t := RingHom.congr_fun he t
    rw [mul_comm (f b) x.val, hx, ← he' a, ← he' b, ← map_mul, mul_left_comm]
    rw [(c.isUnit_ι P).mul_val_inv, mul_one]
  obtain ⟨z, hz⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) X
  exact ⟨G z, by simpa only [map_natCast, map_sub, map_pow, hX] using map_dvd G hz⟩

include hf in
/-- A complete uniform Tate ring is perfectoid if fractions of a continuous
image of a complete perfectoid Tate ring are dense. The denominators may vary. -/
theorem dense_fractions [IsUniform B]
    (hd : Dense {x : B | ∃ a b : A, IsUnit (f b) ∧ x * f b = f a}) :
    IsPerfectoidTateRing p B := by
  obtain ⟨π⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  let F := f.restrict (S) (T) fun _ h ↦ mem_powerBoundedSubring.mpr
    ((mem_powerBoundedSubring.mp h).map_of_isTateRing hf.continuousAt)
  have hv : IsPseudoUniformizer (F (π.rootPB 1) : B) := by
    change IsPseudoUniformizer (f (π.rootPB 1))
    rw [π.coe_rootPB]
    exact (π.isPseudoUniformizer_root _).map hf
  have hdiv := map_dvd F (π.rootPB_pow_dvd 1)
  rw [map_natCast, map_pow] at hdiv
  apply IsPerfectoidTateRing.of_surjective (F (π.rootPB 1)) hv hdiv
  intro x
  let d := F (π.rootPB 1) ^ p
  have hu : IsUnit d.val := by unfold d; rw [Subring.coe_pow]; exact hv.isUnit.pow _
  let l := fun y : B ↦ (x.val - y) * (↑hu.unit⁻¹ : B)
  have hl : Continuous l := (continuous_const.sub continuous_id).mul continuous_const
  obtain ⟨y, hy, ha⟩ := hd.exists_mem_open ((isOpen_powerBoundedSubring B).preimage hl)
    ⟨x.val, by change l x.val ∈ T; unfold l; rw [sub_self, zero_mul]; exact zero_mem _⟩
  let t : T := ⟨l y, ha⟩
  have he : (x - d * t).val = y := by
    change x.val - d.val * ((x.val - y) * ↑hu.unit⁻¹) = y
    rw [mul_left_comm, hu.mul_val_inv, mul_one, sub_sub_cancel]
  obtain ⟨a, b, hb, hy'⟩ := hy
  obtain ⟨z, hz⟩ := bounded_fraction_root p f hf (x - d * t) a b hb (by rw [he, hy'])
  refine ⟨z, ?_⟩
  rw [← sub_add_sub_cancel x (x - d * t) (z ^ p), sub_sub_cancel]
  exact dvd_add (dvd_mul_right _ _) (hdiv.trans hz)

end ScottishTwentyFive.Eventual.Local
end
