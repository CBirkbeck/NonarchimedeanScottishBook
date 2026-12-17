module

public import LocalPerfectoid.Questions.Q25.Image

/-! # Fixed precision on the original, possibly nonreduced affinoid

The image quotient need not be onto on integral elements. This causes
only a shift of the iterate: after that shift both integrality of a
representative and divisibility by a fixed pseudo-uniformizer lift. -/

@[expose] public section
noncomputable section

namespace ScottishTwentyFive.Eventual
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

section Algebra

variable {R S : Type} [CommRing R] [CommRing S]

/-- Eventual surjectivity and eventual reflection of divisibility suffice. -/
theorem transfer (σ : R →+* R) (τ : S →+* S) (q : R →+* S) (w : R) (n p : ℕ)
    (hf : σ w = w)
    (hc : ∀ (m : ℕ) x, q ((σ ^ m) x) = (τ ^ m) (q x))
    (hs : ∀ y, ∃ x, q x = (τ ^ n) y)
    (hr : ∀ x, q w ∣ q x → w ∣ (σ ^ n) x) :
    (∀ a, ∃ m : ℕ, ∃ b, w ∣ (σ ^ m) a - b ^ p) ↔
      ∀ a, ∃ m : ℕ, ∃ b, q w ∣ (τ ^ m) a - b ^ p := by
  constructor
  · intro a y
    obtain ⟨x, hx⟩ := hs y
    obtain ⟨m, b, hb⟩ := a x
    refine ⟨m + n, q b, ?_⟩
    have h := map_dvd q hb
    rw [map_sub, map_pow, hc, hx] at h
    rw [pow_add]
    exact h
  · intro a x
    obtain ⟨m, y, hy⟩ := a (q x)
    obtain ⟨b, hb⟩ := hs y
    have hw : (τ ^ n) (q w) ∣ (τ ^ n) ((τ ^ m) (q x) - y ^ p) := map_dvd _ hy
    have hv : q w ∣ q ((σ ^ (n + m)) x - b ^ p) := by
      rw [map_sub, map_pow, hc, hb, pow_add]
      rw [map_sub, map_pow] at hw
      rw [← hc, show (σ ^ n) w = w from by rw [RingHom.coe_pow, iterate_fixed hf]] at hw
      exact hw
    have h := hr _ hv
    rw [map_sub, map_pow] at h
    refine ⟨n + (n + m), (σ ^ n) b, ?_⟩
    rw [pow_add]
    exact h

end Algebra

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A)

local notation "σ" => f.powerBoundedMap hA hA

theorem pb_pow (m : ℕ) (x : powerBoundedSubring A) :
    ((σ ^ m) x : A) = (f.toRingHom ^ m) x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ' f.toRingHom]
    exact (f.coe_powerBoundedMap hA hA _).trans (congrArg f ih)

variable (n : ℕ) [IsClosed (equations f n : Set A)]

local notation "J" => equations f n
local notation "α" => Ideal.Quotient.mk (equations f n)
local notation "q" => AlgHom.powerBoundedMap (Ideal.Quotient.mkₐ K J) hA (hA.quotient J)
local notation "τ" => AlgHom.powerBoundedMap (next f n) (hA.quotient J) (hA.quotient J)

theorem pb_comm (m : ℕ) (x : powerBoundedSubring A) :
    q ((σ ^ m) x) = (τ ^ m) (q x) := by
  apply Subtype.ext
  rw [AlgHom.coe_powerBoundedMap, pb_pow, pb_pow, AlgHom.coe_powerBoundedMap]
  exact (DFunLike.congr_fun (comm f n m) x.val).symm

theorem pb_surjective (y : powerBoundedSubring (Q f n)) :
    ∃ x : powerBoundedSubring A, q x = (τ ^ n) y := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective y.val
  have hm := bounded_iterate hA f n a (ha.symm ▸ y.property)
  refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
  rw [AlgHom.coe_powerBoundedMap, pb_pow, ← ha]
  exact (DFunLike.congr_fun (comm f n n) a).symm

theorem pb_reflect (w : powerBoundedSubring A) (hw : IsUnit (w : A))
    (hf : σ w = w) (x : powerBoundedSubring A) (hx : q w ∣ q x) :
    w ∣ (σ ^ n) x := by
  obtain ⟨b, hb⟩ := hx
  let c := (↑hw.unit⁻¹ : A) * (x : A)
  have he : (w : A) * c = x := by
    unfold c
    rw [← mul_assoc, hw.mul_val_inv, one_mul]
  have hc : α c = (b : Q f n) := by
    apply (hw.map α).mul_left_cancel
    rw [← map_mul, he]
    simpa only [Subring.coe_mul, AlgHom.coe_powerBoundedMap,
      Ideal.Quotient.mkₐ_eq_mk] using congrArg Subtype.val hb
  have hm := bounded_iterate hA f n c (hc.symm ▸ b.property)
  refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
  have hf' : (f.toRingHom ^ n) w = (w : A) := by
    rw [← pb_pow hA, RingHom.coe_pow, iterate_fixed hf]
  rw [pb_pow]
  change _ = (w : A) * (f.toRingHom ^ n) c
  exact (congrArg (f.toRingHom ^ n) he.symm).trans (by rw [map_mul, hf'])

/-- The test on the original power-bounded subring is invariant under
passage to any reduced iterate image. -/
theorem precision_iff (p : ℕ) (w : powerBoundedSubring A) (hw : IsUnit (w : A))
    (hf : σ w = w) :
    (∀ a, ∃ m : ℕ, ∃ b, w ^ p ∣ (σ ^ m) a - b ^ p) ↔
      ∀ a, ∃ m : ℕ, ∃ b, (q w) ^ p ∣ (τ ^ m) a - b ^ p := by
  rw [← map_pow]
  have h : σ (w ^ p) = w ^ p := by rw [map_pow, hf]
  exact transfer σ τ q (w ^ p) n p h (pb_comm hA f n) (pb_surjective hA f n)
    (pb_reflect hA f n _ (hw.pow p) h)

variable (hf : f.Finite) (p : ℕ) [Fact p.Prime]

include hf in
/-- A fixed-precision criterion for every finite endomorphism of a strict
affinoid, including nilpotents and components lost under iteration. -/
theorem affinoid_iff_precision (w : powerBoundedSubring A)
    (hw : IsPseudoUniformizer (w : A)) (hf₀ : f (w : A) = (w : A))
    (hd : w ^ p ∣ (p : powerBoundedSubring A)) :
    AffinoidLimit f.toRingHom p ↔
      ∀ a, ∃ m : ℕ, ∃ b, w ^ p ∣ (σ ^ m) a - b ^ p := by
  have := hA.isNoetherianRing
  obtain ⟨m, hm⟩ := stabilizes f
  let := hA.isClosed_ideal (equations f m)
  let := reduced f m
  let := IsTateRing.of_normedAlgebra K (Q f m)
  have hfw : σ w = w := Subtype.ext ((f.coe_powerBoundedMap hA hA w).trans hf₀)
  let φ := (Ideal.Quotient.mkₐ K (equations f m)).powerBoundedMap hA (hA.quotient _)
  have he (x : powerBoundedSubring A) :
      (φ x : Q f m) = Ideal.Quotient.mk (equations f m) x :=
    AlgHom.coe_powerBoundedMap _ _ _ x
  have hw' : IsPseudoUniformizer (φ w : Q f m) := by
    rw [he]
    exact hw.map continuous_quotient_mk'
  have hf' : next f m (φ w) = (φ w : Q f m) := by
    rw [he, next_mk, hf₀]
  have hd' : (φ w) ^ p ∣ (p : powerBoundedSubring (Q f m)) := by
    simpa only [map_pow, map_natCast] using map_dvd φ hd
  exact (image_iff hA f m p).trans
    ((Affinoid.affinoid_iff_precision (hA.quotient _) (next f m)
      (finite f m hf) (injective f m hm) p (φ w) hw' hf' hd').trans
        (precision_iff hA f m p w hw.isUnit hfw).symm)

end ScottishTwentyFive.Eventual
end
