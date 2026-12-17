module

public import LocalPerfectoid.Questions.Q20.TwentyPolynomial
public import LocalPerfectoid.Questions.Q03.InvariantRoots

/-!
# Finite descent for Problem 20 before completion

Frobenius surjectivity modulo an invariant parameter descends on the
integral lattice. A sufficiently deep invariant root of the parameter
is used only in the proof. The resulting precision is independent of
the order of the group. This allows a different finite group and a
different splitting algebra for each input to Frobenius.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Descent
open TauCeti TauCeti.Huber TauCeti.Perfectoid
open LocalPerfectoid.ScottishBook.InvariantRoots

variable {p : ℕ} [hp : Fact p.Prime]
variable {R : Type} [CommRing R] {G : Type} [Group G] [MulSemiringAction G R]

theorem fixed_dvd (a b : FixedPoints.subring R G)
    (hreg : IsLeftRegular (a : R)) (h : (a : R) ∣ (b : R)) : a ∣ b := by
  obtain ⟨c, hc⟩ := h
  have hfix (g : G) : g • c = c := by
    apply hreg
    change (a : R) * (g • c) = (a : R) * c
    have ha : g • (a : R) = a := a.property g
    have hb : g • (b : R) = b := b.property g
    rw [← hc, ← hb, hc, smul_mul', ha]
  exact ⟨⟨c, hfix⟩, Subtype.ext hc⟩

omit hp in
private theorem roots_mod {v : R} (hs : ∀ x : R, ∃ y, v ∣ x - y ^ p)
    (x : R) (n : ℕ) : ∃ y, v ∣ x - y ^ (p ^ n) := by
  induction n with
  | zero => exact ⟨x, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨y, hy⟩ := hs z
    refine ⟨y, ?_⟩
    rw [pow_succ', pow_mul]
    simpa only [sub_add_sub_cancel] using
      dvd_add hz (hy.trans (sub_dvd_pow_sub_pow z (y ^ p) (p ^ n)))

private theorem sub_pow_dvd {x y v : R} (n : ℕ) (hd : v ∣ (p : R))
    (h : v ∣ x ^ (p ^ n) - y ^ (p ^ n)) : v ∣ (x - y) ^ (p ^ n) := by
  obtain ⟨r, hr⟩ := (Commute.all (x - y) y).exists_add_pow_prime_pow_eq hp.out n
  rw [sub_add_cancel] at hr
  rw [hr, add_right_comm, add_sub_cancel_right, mul_assoc, mul_assoc,
    dvd_add_left (hd.trans (dvd_mul_right _ _))] at h
  exact h

variable [Fintype G]

/-- The root of the parameter is required only at the depth determined
by the p-part of the group order. No invertibility of that order is needed. -/
theorem fixed_precision (v u : FixedPoints.subring R G)
    (he : u ^ (p ^ (multiplicity p (Fintype.card G) + 1)) = v)
    (hd : (v : R) ^ p ∣ (p : R))
    (hreg : IsLeftRegular (u : R))
    (hc : ∀ (a : R) {n : ℕ}, n ≠ 0 → ((u : R) ^ p) ^ n ∣ a ^ n → (u : R) ^ p ∣ a)
    (hs : ∀ x : R, ∃ y, (v : R) ^ p ∣ x - y ^ p) :
    ∀ x : FixedPoints.subring R G, ∃ y, v ^ p ∣ x - y ^ p := by
  let k := multiplicity p (Fintype.card G)
  let n := p ^ (k + 1)
  have hn : n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hv : (u : R) ^ n = (v : R) := congrArg Subtype.val he
  have ht : ((u : R) ^ p) ^ n = (v : R) ^ p := by
    rw [← pow_mul, mul_comm, pow_mul, hv]
  apply Split.change_precision (u := u)
    (fixed_dvd _ _ (by change IsLeftRegular ((v : R) ^ p); rw [← hv]; exact (hreg.pow n).pow p) hd)
    _ n (by rw [← pow_mul, mul_comm, pow_mul, show u ^ n = v from he])
  intro x
  obtain ⟨y, hy⟩ := roots_mod hs (x : R) (k + 1)
  have hgy (g : G) : (u : R) ^ p ∣ g • y - y := by
    apply hc _ hn
    rw [ht]
    apply sub_pow_dvd _ hd
    have hg := map_dvd (MulSemiringAction.toRingHom G R g) hy
    have hx : g • (x : R) = x := x.property g
    have hv' : g • (v : R) = v := v.property g
    simp only [map_pow, map_sub, MulSemiringAction.toRingHom_apply, hx, hv'] at hg
    simpa only [sub_sub_sub_cancel_left] using dvd_sub hy hg
  have htv : (u : R) ^ p ∣ (v : R) ^ p :=
    ht ▸ dvd_pow_self _ hn
  obtain ⟨z, hz, hz'⟩ := invariant_approximation p G ((u : R) ^ p) y (htv.trans hd) hgy
  refine ⟨⟨z, hz⟩, fixed_dvd _ _ (hreg.pow p) ?_⟩
  change (u : R) ^ p ∣ (x : R) - z ^ p
  rw [pow_succ, pow_mul] at hy
  simpa only [k, sub_add_sub_cancel] using
    dvd_add (htv.trans hy) (hz'.trans (sub_dvd_pow_sub_pow _ z p))

end ScottishTwenty.Descent

namespace ScottishTwenty.Descent
open TauCeti TauCeti.Huber TauCeti.Perfectoid Collision

variable {p : ℕ} [hp : Fact p.Prime]
    {P ι G : Type} [CommRing P] [Fintype ι] [Group G] [Fintype G]
    [UniformSpace P] [IsUniformAddGroup P] [IsTopologicalRing P] [IsTateRing P]
    [CompleteSpace P] [T2Space P] [IsPerfectoidTateRing p P]

/-- The finite group acts on the bounded tuples. This includes an action
which permutes the coordinates and also acts on the splitting ring. -/
theorem fixed_uniform_precision (C : Subalgebra P (ι → P)) [MulSemiringAction G (plus P C)]
    (ha : AlgebraicApproximation p (powerBoundedSubring P)) (hs : Split.SquareCube C)
    (v u : powerBoundedSubring P) (hv : IsPseudoUniformizer (v : P))
    (hd : v ^ p ∣ (p : powerBoundedSubring P))
    (he : u ^ (p ^ (multiplicity p (Fintype.card G) + 1)) = v)
    (hvf : ∀ g : G, MulSemiringAction.toRingHom G (plus P C) g (parameter C v) = parameter C v)
    (huf : ∀ g : G, MulSemiringAction.toRingHom G (plus P C) g (parameter C u) = parameter C u) :
    ∀ x : FixedPoints.subring (plus P C) G, ∃ y,
      (⟨parameter C v, hvf⟩ : FixedPoints.subring (plus P C) G) ^ p ∣ x - y ^ p := by
  have hu : IsUnit (u : P) := by
    apply (isUnit_pow_iff (n := p ^ (multiplicity p (Fintype.card G) + 1))
      (pow_ne_zero _ hp.out.ne_zero)).mp
    rw [← Subring.coe_pow, he]
    exact hv.isUnit
  have hcu : IsUnit (algebraMap (plus P C) C (parameter C u)) :=
    hu.map (algebraMap P C)
  refine fixed_precision _ ⟨parameter C u, huf⟩ (Subtype.ext ?_) ?_ ?_ ?_
    (Split.uniform_precision C ha hs v hv hd)
  · change parameter C u ^ _ = parameter C v
    rw [parameter, ← map_pow, he]
  · change parameter C v ^ p ∣ (p : plus P C)
    simpa only [parameter, map_pow, map_natCast] using map_dvd (algebraMap _ (plus P C)) hd
  · intro a b hab
    exact Subtype.ext (hcu.mul_right_inj.mp (congrArg Subtype.val hab))
  · intro a n hn
    have hunit : IsUnit (algebraMap (plus P C) C (parameter C u ^ p)) := by
      rw [map_pow]
      exact hcu.pow p
    exact (IsIntegrallyClosedIn.pow_dvd_pow_iff hn hunit).mp

variable {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A]
    [IsTopologicalRing A] [IsTateRing A] [Algebra A B]

/-- A presentation for one bounded element. The index set, group, splitting
ring, subalgebra and evaluation can all vary with the element. Only the
indicated value has to be in the image of evaluation. -/
inductive HasPresentation (p : ℕ) [Fact p.Prime] (v : PseudoUniformizerRoots p A)
    (b : plus A B) : Prop where
  | mk {P ι G : Type} [CommRing P] [Fintype ι] [Group G] [Fintype G]
      [UniformSpace P] [IsUniformAddGroup P] [IsTopologicalRing P] [IsTateRing P]
      [CompleteSpace P] [T2Space P] [IsPerfectoidTateRing p P]
      (C : Subalgebra P (ι → P)) [MulSemiringAction G (plus P C)]
      (ha : AlgebraicApproximation p (powerBoundedSubring P)) (hs : Split.SquareCube C)
      (s : powerBoundedSubring A →+* powerBoundedSubring P)
      (hv : IsPseudoUniformizer (s (v.rootPB 0) : P))
      (hf : ∀ a, ∀ g : G, MulSemiringAction.toRingHom G (plus P C) g (parameter C (s a)) =
        parameter C (s a))
      (f : FixedPoints.subring (plus P C) G →+* plus A B)
      (hfv : f ⟨parameter C (s (v.rootPB 0)), hf _⟩ = parameter B (v.rootPB 0))
      (x : FixedPoints.subring (plus P C) G) (hx : f x = b)

theorem HasPresentation.root {v : PseudoUniformizerRoots p A} {b : plus A B}
    (h : HasPresentation p v b) : ∃ z, parameter B (v.rootPB 0) ^ p ∣ b - z ^ p := by
  cases h with
  | @mk P ι G _ _ _ _ _ _ _ _ _ _ _ C _ ha hs s hv hf f hfv x hx =>
    let n := multiplicity p (Fintype.card G) + 1
    have hd : s (v.rootPB 0) ^ p ∣ (p : powerBoundedSubring P) := by
      simpa only [map_pow, map_natCast] using map_dvd s (v.rootPB_pow_dvd 0)
    have he : s (v.rootPB n) ^ (p ^ n) = s (v.rootPB 0) := by
      rw [← map_pow, v.rootPB_pow]
    obtain ⟨y, hy⟩ := fixed_uniform_precision C ha hs _ _ hv hd he (hf _) (hf _) x
    have hy' := map_dvd f hy
    rw [f.map_pow, f.map_sub, f.map_pow, hfv, hx] at hy'
    exact ⟨f y, hy'⟩

/-- Problem 20 for integral algebras admitting a finite invariant presentation
element by element. The group order can be divisible by p and unbounded. -/
theorem perfectoid_of_presentations [Algebra.IsIntegral A B] (v : PseudoUniformizerRoots p A)
    (h : ∀ b : plus A B, HasPresentation p v b)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw := by
  have hv : IsPseudoUniformizer (v.rootPB 0 : A) := by
    simpa only [v.coe_rootPB] using v.isPseudoUniformizer_root 0
  exact completion_of_surjective B w hw _ hv (v.rootPB_pow_dvd 0) (fun b ↦ (h b).root)

end ScottishTwenty.Descent
