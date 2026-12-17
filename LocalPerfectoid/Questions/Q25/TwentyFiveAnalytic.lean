module
public import LocalPerfectoid.Questions.Q18.EighteenLevels
public import LocalPerfectoid.Questions.Q25.TwentyFive

/-!
# Perfectoidness of a completed stationary tower

The tower is given by maps into a Hausdorff complete uniform Tate ring.
No assumption on the characteristic of the finite levels is needed.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive
open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {A B : Type*} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsTateRing A]
    [CommRing B] [UniformSpace B] [IsTopologicalRing B] [IsTateRing B]

/-- Embeddings of a stationary tower with its transition on integral elements. -/
structure Presentation (σ : powerBoundedSubring A →+* powerBoundedSubring A)
    (ι : ℕ → A →+* B) : Prop where
  continuous : ∀ i, Continuous (ι i)
  integral : ∀ i x, ι i x ∈ powerBoundedSubring B ↔ x ∈ powerBoundedSubring A
  transition : ∀ i (x : powerBoundedSubring A), ι (i + 1) (σ x) = ι i x
  dense : Dense (⋃ i, Set.range (ι i))

variable {σ : powerBoundedSubring A →+* powerBoundedSubring A}
    {ι : ℕ → A →+* B} (T : Presentation σ ι)

namespace Presentation

def level (i : ℕ) : powerBoundedSubring A →+* powerBoundedSubring B :=
  ((ι i).comp (powerBoundedSubring A).subtype).codRestrict _
    (fun x ↦ (T.integral i x).mpr x.property)

theorem pull (i n : ℕ) (x : powerBoundedSubring A) :
    T.level (i + n) ((σ ^ n) x) = T.level i x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', ← ih]
    exact Subtype.ext (T.transition (i + n) _)

theorem fixed {w : powerBoundedSubring A} (hw : σ w = w) (i : ℕ) :
    T.level i w = T.level 0 w := by
  induction i with
  | zero => rfl
  | succ i ih =>
    refine Eq.trans ?_ ih
    exact (congrArg (T.level (i + 1)) hw.symm).trans (Subtype.ext (T.transition i w))

theorem reflect (i : ℕ) {a x : powerBoundedSubring A} (ha : IsUnit (a : A))
    (hd : T.level i a ∣ T.level i x) : a ∣ x := by
  obtain ⟨b, hb⟩ := hd
  let c := (↑ha.unit⁻¹ : A) * (x : A)
  have he : (a : A) * c = x := by unfold c; rw [← mul_assoc, ha.mul_val_inv, one_mul]
  have hc : ι i c = (b : B) := by
    apply (ha.map (ι i)).mul_left_cancel
    rw [← map_mul, he]
    exact congrArg Subtype.val hb
  have hm := (T.integral i c).mp (by rw [hc]; exact b.property)
  exact ⟨⟨c, hm⟩, Subtype.ext he.symm⟩

theorem approx (x w : powerBoundedSubring B) (hu : IsUnit (w : B)) :
    ∃ i y, w ∣ T.level i y - x := by
  obtain ⟨i, b, ⟨y, hy⟩, hb⟩ := ScottishEighteen.approx_at_level
    (fun i ↦ (ι i).range) T.dense x w hu
  have hy' := (T.integral i y).mp (show ι i y ∈ powerBoundedSubring B by rw [hy]; exact b.property)
  exact ⟨i, ⟨y, hy'⟩, (show T.level i ⟨y, hy'⟩ = b from Subtype.ext hy).symm ▸ hb⟩

variable [CompleteSpace B] [T2Space B] [IsUniformAddGroup B] [IsUniform B]

include T in
/-- The finite-iterate test uses only the initial ring and one fixed precision. -/
theorem perfectoid_iff (p : ℕ) [Fact p.Prime] (w : powerBoundedSubring A)
    (hu : IsPseudoUniformizer (w : A)) (hw : σ w = w) (hd : w ^ p ∣ (p : powerBoundedSubring A)) :
    IsPerfectoidTateRing p B ↔
      ∀ a, ∃ n : ℕ, ∃ b, w ^ p ∣ (σ ^ n) a - b ^ p := by
  have hpu : IsPseudoUniformizer (T.level 0 w : B) := hu.map (T.continuous 0)
  have hd' : (T.level 0 w) ^ p ∣ (p : powerBoundedSubring B) := by
    simpa using map_dvd (T.level 0) hd
  have hunit : IsUnit ((↑((T.level 0 w) ^ p)) : B) := hpu.isUnit.pow p
  constructor
  · intro h a
    obtain ⟨b, hb⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) (T.level 0 a)
    obtain ⟨n, y, hy⟩ := T.approx b _ hunit
    refine ⟨n, y, T.reflect n (hu.isUnit.pow p) ?_⟩
    rw [map_pow, T.fixed hw, map_sub, map_pow, show T.level n ((σ ^ n) a) = T.level 0 a by
      simpa using T.pull 0 n a]
    simpa using dvd_sub (hd'.trans hb) (hy.trans (sub_dvd_pow_sub_pow (T.level n y) b p))
  · intro h
    refine IsPerfectoidTateRing.of_surjective _ hpu hd' fun x ↦ ?_
    obtain ⟨i, a, ha⟩ := T.approx x _ hunit
    obtain ⟨n, b, hb⟩ := h a
    have hr := map_dvd (T.level (i + n)) hb
    rw [map_pow, T.fixed hw, map_sub, T.pull, map_pow] at hr
    exact ⟨T.level (i + n) b, by simpa using dvd_sub hr ha⟩

end Presentation

/-- A single iterate can be checked on generators at a fixed precision.
Here S contains the coefficient elements, and t indexes the variables. -/
theorem generators {R I : Type*} [CommRing R] (f : R →+* R) (p : ℕ) [Fact p.Prime]
    {w : R} (hp : w ^ p ∣ (p : R)) (hw : f w = w) (S : Set R) (t : I → R)
    (hg : Subring.closure (S ∪ Set.range t ∪ {x | w ^ p ∣ x}) = ⊤)
    (hc : ∀ x ∈ S, f x = x ∧ ∃ y, w ^ p ∣ x - y ^ p)
    (n : ℕ) (ht : ∀ i, ∃ y, w ^ p ∣ (f ^ n) (t i) - y ^ p) :
    ∀ x, ∃ y, w ^ p ∣ (f ^ n) x - y ^ p := by
  let J := Ideal.span {w ^ p}
  have hpJ : (p : R) ∈ J := Ideal.mem_span_singleton.mpr hp
  let U := (Ideal.Quotient.powMk p hpJ).range.comap ((Ideal.Quotient.mk J).comp (f ^ n))
  have hu (x : R) : x ∈ U ↔ ∃ y, w ^ p ∣ (f ^ n) x - y ^ p := by
    simp only [U, Subring.mem_comap, RingHom.mem_range, RingHom.comp_apply,
      Ideal.Quotient.powMk_apply]
    apply exists_congr
    intro y
    rw [eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  have htop : ⊤ ≤ U := by
    rw [← hg, Subring.closure_le]
    rintro x ((hx | ⟨i, rfl⟩) | hx)
    · obtain ⟨hfx, hy⟩ := hc x hx
      apply (hu x).mpr
      rw [RingHom.coe_pow, Function.iterate_fixed hfx]
      exact hy
    · exact (hu _).mpr (ht i)
    · have hdiv := map_dvd (f ^ n) (show w ^ p ∣ x from hx)
      have he : (f ^ n) w = w := by rw [RingHom.coe_pow, Function.iterate_fixed hw]
      rw [map_pow, he] at hdiv
      exact (hu _).mpr ⟨0, by simpa [zero_pow (Fact.out : p.Prime).ne_zero] using hdiv⟩
  exact fun x ↦ (hu x).mp (htop (Subring.mem_top x))

variable {D I : Type*} [CommRing D]

/-- A reduction with finitely many lifted coordinates. For any finite list of errors
vanishing in the reduction, a common small scalar controls those errors. At this
precision the coordinates and fixed coefficients generate the integral ring. -/
structure ReductionData (p : ℕ) (σ : powerBoundedSubring A →+* powerBoundedSubring A)
    (r : powerBoundedSubring A →+* D) (τ : D →+* D) (t : I → powerBoundedSubring A) : Prop where
  surj : Function.Surjective r
  compat : ∀ x, r (σ x) = τ (r x)
  precision : ∀ e : I → powerBoundedSubring A, (∀ i, r (e i) = 0) →
    ∃ w : powerBoundedSubring A, IsPseudoUniformizer (w : A) ∧ σ w = w ∧
      w ^ p ∣ (p : powerBoundedSubring A) ∧ r w = 0 ∧ (∀ i, w ^ p ∣ e i) ∧
      ∃ S : Set (powerBoundedSubring A),
        Subring.closure (S ∪ Set.range t ∪ {x | w ^ p ∣ x}) = ⊤ ∧
        ∀ x ∈ S, σ x = x ∧ ∃ y, w ^ p ∣ x - y ^ p

variable [CompleteSpace B] [T2Space B] [IsUniformAddGroup B] [IsUniform B]

include T in
/-- Frobenius on the direct limit of the reduced levels detects perfectoidness
of the analytic completion. The reduction need not be modulo a principal ideal. -/
theorem Presentation.perfectoid_iff_reduction [Fintype I] (p : ℕ) [Fact p.Prime]
    {r : powerBoundedSubring A →+* D} {τ : D →+* D} {t : I → powerBoundedSubring A}
    (H : ReductionData p σ r τ t) :
    IsPerfectoidTateRing p B ↔ Function.Surjective (fun x : Tower τ ↦ x ^ p) := by
  have he (x) (n : ℕ) : r ((σ ^ n) x) = (τ ^ n) (r x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ' τ]
      exact (H.compat _).trans (congrArg τ ih)
  rw [surjective_power_iff]
  constructor
  · intro h a
    obtain ⟨w, hu, hw, hp, hr, -⟩ := H.precision (fun _ ↦ 0) fun _ ↦ map_zero r
    obtain ⟨x, rfl⟩ := H.surj a
    obtain ⟨n, b, c, hc⟩ := (T.perfectoid_iff p w hu hw hp).mp h x
    refine ⟨n, r b, sub_eq_zero.mp ?_⟩
    have ha := congrArg r hc
    rw [map_sub, he, map_pow, map_mul, map_pow, hr, zero_pow (Fact.out : p.Prime).ne_zero,
      zero_mul] at ha
    exact ha
  · intro h
    choose m y hy using fun i ↦ h (r (t i))
    let n := Finset.univ.sup m
    have hn (i : I) : m i ≤ n := Finset.le_sup (f := m) (Finset.mem_univ i)
    choose b hb using fun i ↦ H.surj ((τ ^ (n - m i)) (y i))
    let e := fun i ↦ (σ ^ n) (t i) - (b i) ^ p
    have hzero (i : I) : r (e i) = 0 := by
      unfold e
      rw [map_sub, he, map_pow, hb, ← map_pow, ← hy]
      apply sub_eq_zero.mpr
      change (τ ^ n) (r (t i)) = ((τ ^ (n - m i)) * (τ ^ m i)) (r (t i))
      rw [← pow_add, Nat.sub_add_cancel (hn i)]
    obtain ⟨w, hu, hw, hp, _, hd, S, hg, hc⟩ := H.precision e hzero
    have hall := generators σ p hp hw S t hg hc n fun i ↦ ⟨b i, hd i⟩
    exact (T.perfectoid_iff p w hu hw hp).mpr fun x ↦ ⟨n, hall x⟩

open MvPolynomial in
include T in
/-- The finite Jacobian test on a completed tower with polynomial reduction. -/
theorem Presentation.jacobian_criterion [Fintype I] {k : Type*} [Field k]
    (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {r : powerBoundedSubring A →+* MvPolynomial I k}
    {τ : MvPolynomial I k →ₐ[k] MvPolynomial I k} {t : I → powerBoundedSubring A}
    (H : ReductionData p σ r τ.toRingHom t) (hinj : Function.Injective τ) :
    IsPerfectoidTateRing p B ↔
    ∀ a i : I, pderiv i ((τ.toRingHom ^ Fintype.card I) (X a)) = 0 :=
  (T.perfectoid_iff_reduction p H).trans (polydisc_criterion τ p hinj)

end ScottishTwentyFive
