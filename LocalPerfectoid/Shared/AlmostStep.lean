module
public import LocalPerfectoid.Shared.PerfectoidRetract
public import TauCeti.RingTheory.Huber.Completion.Uniform
public import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Existence

/-!
# A bounded loss criterion for perfectoidness

For an open bounded subring D of a Tate ring, inverse Frobenius on D
is allowed to lose one power of a sufficiently small parameter w.
Applying the estimate to all powers at once bounds the power-bounded
subring by w⁻³ D. This argument works before separated completion.
-/
public section
namespace LocalPerfectoid.ScottishBook.Step
open TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace Topology
open scoped Pointwise

variable {p : ℕ} [hp : Fact p.Prime] {S : Type*} [CommRing S] [UniformSpace S]
    [IsUniformAddGroup S] [IsTopologicalRing S] [IsTateRing S]

omit [IsUniformAddGroup S] [IsTopologicalRing S] [IsTateRing S] in
theorem bounded_loss (D : Subring S) (hD : (D : Set S) ∈ 𝓝 0)
    (w : D) (hw : IsPseudoUniformizer (w : S))
    (hi : ∀ a : D, (w ^ 2) ^ p ∣ a ^ p → w ∣ a)
    (x : S) (hx : IsPowerBounded x) : (w : S) ^ 3 * x ∈ D := by
  obtain ⟨n, hn⟩ := (isPowerBounded_iff.mp hx).exists_pow_mul_subset
    hw.isTopologicallyNilpotent hD
  have h : ∀ m : ℕ, (w : S)^n * x^m ∈ D :=
    fun m ↦ hn (Set.mem_mul.mpr ⟨_,rfl,_,⟨m,rfl⟩,rfl⟩)
  clear hn
  induction n with
  | zero =>
    simpa using D.mul_mem (D.pow_mem w.property 3) (h 1)
  | succ n ih =>
    by_cases hn : n+1 ≤ 3
    · have h' := D.mul_mem (D.pow_mem w.property (3-(n+1))) (h 1)
      rwa [pow_one, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hn] at h'
    apply ih
    intro m
    let a : D := ⟨_,h m⟩
    have hnum : 2*p + (n+1) ≤ (n+1)*p := by
      have hp' := hp.out.two_le
      nlinarith
    have hd : (w^2)^p ∣ a^p := by
      refine ⟨w^((n+1)*p - (2*p + (n+1))) * ⟨_, h (m*p)⟩, ?_⟩
      apply Subtype.ext
      change ((w:S)^(n+1)*x^m)^p = ((w:S)^2)^p *
        ((w:S)^((n+1)*p - (2*p + (n+1))) * ((w:S)^(n+1)*x^(m*p)))
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc, ← mul_assoc,
        ← pow_add, ← pow_add]
      congr 2
      omega
    obtain ⟨b,hb⟩ := hi a hd
    have he : (w:S)^(n+1)*x^m = w * (b:S) := congrArg Subtype.val hb
    rw [pow_succ', mul_assoc] at he
    rw [hw.isUnit.mul_left_cancel he]
    exact b.property

theorem perfectoid_completion_of_approx (p : ℕ) [hp : Fact p.Prime] [IsUniform S]
    (t : powerBoundedSubring S) (ht : IsPseudoUniformizer (t : S))
    (hdiv : t^p ∣ (p : powerBoundedSubring S))
    (ha : ∀ x : powerBoundedSubring S, ∃ y, t^p ∣ x - y^p) :
    IsPerfectoidTateRing p (Completion S) := by
  let C := powerBoundedSubring (Completion S)
  let f : S →+* Completion S := Completion.coeRingHom
  let g := f.restrict (powerBoundedSubring S) C fun _ hx ↦
    mem_powerBoundedSubring.mpr (isPowerBounded_completion_coe_iff.mpr
      (mem_powerBoundedSubring.mp hx))
  have hu : IsPseudoUniformizer ((g t : C) : Completion S) :=
    ht.map (show Continuous f from Completion.continuous_coe S)
  apply IsPerfectoidTateRing.of_surjective (g t) hu
  · simpa only [map_pow,map_natCast] using map_dvd g hdiv
  intro x
  let u := (hu.isUnit.pow p).unit
  have hopen : IsOpen ((fun z : Completion S ↦ ↑u⁻¹ * ((x : Completion S) - z)) ⁻¹'
      (C : Set (Completion S))) :=
    (isOpen_powerBoundedSubring _).preimage (by fun_prop)
  obtain ⟨a,ha'⟩ := Completion.denseRange_coe.exists_mem_open hopen
    ⟨(x:Completion S), by simp [C.zero_mem]⟩
  let e : C := ⟨↑u⁻¹ * ((x : Completion S) - f a),ha'⟩
  have he : (x : Completion S) - f a = (↑(g t) : Completion S)^p * (e : Completion S) := by
    change _ = (u : Completion S) * (↑u⁻¹ * _)
    rw [Units.mul_inv_cancel_left]
  have hpb : a ∈ powerBoundedSubring S := by
    apply mem_powerBoundedSubring.mpr
    apply isPowerBounded_completion_coe_iff.mp
    apply mem_powerBoundedSubring.mp
    change f a ∈ C
    rw [← sub_sub_cancel (x : Completion S) (f a), he]
    exact C.sub_mem x.property (C.mul_mem (C.pow_mem (g t).property p) e.property)
  obtain ⟨y,hy⟩ := ha ⟨a,hpb⟩
  refine ⟨g y, ?_⟩
  rw [← sub_add_sub_cancel x (g ⟨a,hpb⟩) (g y ^ p)]
  apply dvd_add
  · exact ⟨e,Subtype.ext he⟩
  · simpa only [map_pow,map_sub] using map_dvd g hy

theorem perfectoid_of_loss (p : ℕ) [hp : Fact p.Prime]
    (D : Subring S) (hD : (D : Set S) ∈ 𝓝 0) (hb : IsBounded (D : Set S))
    (w : D) (hw : IsPseudoUniformizer (w : S))
    (hd : w^(4*p) ∣ (p:D))
    (hi : ∀ a : D, (w ^ 2) ^ p ∣ a ^ p → w ∣ a)
    (hs : ∀ a : D, ∃ b, (p:D) ∣ a - b^p) : IsPerfectoidTateRing p (Completion S) := by
  have bound := bounded_loss D hD w hw hi
  have hU : IsUniform S := by
    apply isUniform_iff_isBounded_powerBoundedSubring.mpr
    let u := (hw.isUnit.pow 3).unit
    apply ((isBounded_singleton (↑u⁻¹ : S)).mul hb).subset
    intro x hx
    exact Set.mem_mul.mpr ⟨_,rfl,_,bound x (mem_powerBoundedSubring.mp hx),
      Units.inv_mul_cancel_left u x⟩
  have hle : D ≤ powerBoundedSubring S := by
    intro x hx
    apply mem_powerBoundedSubring.mpr
    apply isPowerBounded_iff.mpr
    exact hb.subset (by rintro _ ⟨n,rfl⟩; exact D.pow_mem hx n)
  let i := Subring.inclusion hle
  apply perfectoid_completion_of_approx p (i w) hw
  · have he : w^p ∣ (p:D) := (pow_dvd_pow w (show p ≤ 4*p by omega)).trans hd
    simpa only [map_natCast,map_pow] using map_dvd i he
  intro x
  let a : D := ⟨_,bound x (mem_powerBoundedSubring.mp x.property)⟩
  obtain ⟨b,hb'⟩ := hs (w^(3*p-3) * a)
  obtain ⟨c,hc⟩ := hd.trans hb'
  have he := congrArg D.subtype hc
  simp only [map_sub,map_mul,map_pow,Subring.subtype_apply] at he
  have hle3 : 3 ≤ 3*p := by have := hp.out.two_le; omega
  change (w:S)^(3*p-3) * ((w:S)^3 * (x:S)) - (b:S)^p = _ at he
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle3, show 4*p = 3*p + p by omega,
    pow_add, mul_assoc] at he
  let u := (hw.isUnit.pow 3).unit
  let y := (↑u⁻¹ : S) * (b:S)
  have he' : (x:S) - y^p = (w:S)^p * (c:S) := by
    apply (hw.isUnit.pow (3*p)).mul_left_cancel
    rw [mul_sub, pow_mul, ← mul_pow, show (w:S)^3 * y = b from Units.mul_inv_cancel_left u _,
        ← pow_mul]
    exact he
  have hy : y ∈ powerBoundedSubring S := by
    apply mem_powerBoundedSubring.mpr
    apply IsPowerBounded.of_pow hp.out.ne_zero (n := p)
    apply mem_powerBoundedSubring.mp
    rw [← sub_sub_cancel (x:S) (y^p), he']
    exact sub_mem x.property (hle (D.mul_mem (D.pow_mem w.property p) c.property))
  exact ⟨⟨y,hy⟩, i c, Subtype.ext he'⟩

end LocalPerfectoid.ScottishBook.Step
