module

public import LocalPerfectoid.Questions.Q03.InvariantRoots

/-!
# Scottish Book 3. Fixed rings of finite groups on perfectoid Tate rings

Let N be the order of G and k its p-adic valuation. Choose an invariant
pseudouniformizer π such that π^(p^(k+2)) divides p, by taking the orbit
product of a sufficiently deep root of a pseudouniformizer. Reducing
modulo π^p, all conjugates of a p^(k+1)-st root modulo p of a fixed element
agree. The invariant approximation lemma then produces a fixed p-th root
modulo π^p. Divisibility by powers of π descends by cancellation.
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook
open TauCeti TauCeti.Huber TauCeti.Perfectoid

noncomputable section
set_option maxHeartbeats 1200000

variable {A : Type*} [CommRing A] [UniformSpace A]
  [IsTopologicalRing A] [IsTateRing A] (G : Type*) [Group G]
  [MulSemiringAction G A] [ContinuousConstSMul G A]

namespace InvariantRoots

instance powerBoundedAction : IsInvariantSubring G (powerBoundedSubring A) where
  smul_mem g {x} hx := by
    let e := MulSemiringAction.toRingEquiv G A g
    have h : (powerBoundedSubring A).map e.toRingHom = powerBoundedSubring A :=
      map_powerBoundedSubring e (continuous_const_smul g) (continuous_const_smul g⁻¹)
    exact h ▸ (show g • x ∈ (powerBoundedSubring A).map e.toRingHom from
      Subring.mem_map.mpr ⟨x,hx,rfl⟩)

section Finite
variable [Finite G]

theorem uniform_fixed [IsUniform A] : IsUniform (FixedPoints.subring A G) := by
  rw [isUniform_iff_isBounded_powerBoundedSubring, powerBoundedSubring_fixedPoints]
  exact (FixedPoints.subring A G).isBounded_preimage_subtype
    IsUniform.isBounded_powerBoundedSubring

def pbMap : powerBoundedSubring (FixedPoints.subring A G) →+* powerBoundedSubring A :=
  ((FixedPoints.subring A G).subtype.comp (powerBoundedSubring _).subtype).codRestrict
    (powerBoundedSubring A) fun x => by
      exact (powerBoundedSubring_fixedPoints (A := A) G).le x.property

theorem pbMap_injective : Function.Injective (pbMap (A := A) G) :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : powerBoundedSubring A => z.val) h))

theorem pbMap_fixed (x : powerBoundedSubring (FixedPoints.subring A G)) (g : G) :
    g • pbMap G x = pbMap G x :=
  Subtype.ext (x.val.property g)

def pbFixed (x : powerBoundedSubring A) (hx : ∀ g : G, g • x = x) :
    powerBoundedSubring (FixedPoints.subring A G) :=
  ⟨⟨x, fun g => congrArg Subtype.val (hx g)⟩, by
    rw [powerBoundedSubring_fixedPoints]
    exact x.property⟩

@[simp] theorem pbMap_pbFixed (x : powerBoundedSubring A) (hx : ∀ g : G, g • x = x) :
    pbMap G (pbFixed G x hx) = x := rfl

theorem pbMap_unit {a : powerBoundedSubring (FixedPoints.subring A G)}
    (ha : IsUnit a.val) : IsUnit ((pbMap G a).val) :=
  ha.map (FixedPoints.subring A G).subtype

theorem dvd_of_pbMap_dvd {a b : powerBoundedSubring (FixedPoints.subring A G)}
    (ha : IsUnit a.val) (hd : pbMap G a ∣ pbMap G b) : a ∣ b := by
  obtain ⟨c, hc⟩ := hd
  have hfix (g : G) : g • c = c := by
    have he : pbMap G a * (g • c) = pbMap G a * c := by
      rw [← hc, ← pbMap_fixed G b g, hc, smul_mul', pbMap_fixed]
    exact Subtype.ext ((pbMap_unit G ha).mul_right_inj.mp (congrArg Subtype.val he))
  exact ⟨pbFixed G c hfix, pbMap_injective G (by rw [map_mul, pbMap_pbFixed, hc])⟩

end Finite

variable [Fintype G]

theorem pb_orbit_eq (v : powerBoundedSubring A) :
    (orbitProd G v).val = orbitProd G (v : A) := by
  change (powerBoundedSubring A).subtype (orbitProd G v) = _
  rw [orbitProd_def, map_prod, orbitProd_def]
  rfl

def fixedOrbit (v : powerBoundedSubring A) : powerBoundedSubring (FixedPoints.subring A G) :=
  pbFixed G (orbitProd G v) (orbitProd_mem_subring G v)

theorem fixedOrbit_pseudo (v : powerBoundedSubring A) (hv : IsPseudoUniformizer v.val) :
    IsPseudoUniformizer (fixedOrbit G v).val := by
  have he : (fixedOrbit G v).val =
      (⟨orbitProd G (v : A), orbitProd_mem_subring G (v : A)⟩ : FixedPoints.subring A G) :=
    Subtype.ext (pb_orbit_eq G v)
  rw [he]
  exact hv.orbitProd_fixedPoints G

theorem fixedOrbit_dvd (p n : ℕ) (v : powerBoundedSubring A)
    (hv : IsPseudoUniformizer v.val)
    (hd : v ^ (n * Fintype.card G) ∣ (p : powerBoundedSubring A)) :
    (pbMap G (fixedOrbit G v)) ^ n ∣ (p : powerBoundedSubring A) := by
  have hu : IsUnit ((pbMap G (fixedOrbit G v)).val) :=
    pbMap_unit G (fixedOrbit_pseudo G v hv).isUnit
  apply (IsIntegrallyClosedIn.pow_dvd_pow_iff (A := A) (Fintype.card_ne_zero (α := G))
    (a := pbMap G (fixedOrbit G v) ^ n) (by
      rw [Algebra.algebraMap_ofSubring, map_pow]
      exact hu.pow n)).mp
  have hg (g : G) : (g • v) ^ (n * Fintype.card G) ∣ (p : powerBoundedSubring A) := by
    have h := map_dvd (MulSemiringAction.toRingHom G (powerBoundedSubring A) g) hd
    rwa [map_pow, map_natCast] at h
  have h := Finset.prod_dvd_prod_of_dvd (s := Finset.univ) _ _ (fun g _ => hg g)
  rw [Finset.prod_pow, Finset.prod_const, Finset.card_univ, pow_mul] at h
  change (orbitProd G v ^ n) ^ Fintype.card G ∣ _
  rwa [orbitProd_def]

variable [IsUniformAddGroup A] (p : ℕ) [hp : Fact p.Prime] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]

theorem fixed_pseudo_exists (n : ℕ) :
    ∃ π : powerBoundedSubring (FixedPoints.subring A G), IsPseudoUniformizer π.val ∧
      (pbMap G π) ^ n ∣ (p : powerBoundedSubring A) := by
  obtain ⟨u⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  let m := n * Fintype.card G
  have hv : IsPseudoUniformizer (u.rootPB m).val := by
    simpa only [u.coe_rootPB] using u.isPseudoUniformizer_root m
  refine ⟨fixedOrbit G (u.rootPB m), fixedOrbit_pseudo G _ hv, fixedOrbit_dvd G _ _ _ hv ?_⟩
  have h : m ≤ p ^ m := (Nat.lt_pow_self hp.out.one_lt).le
  refine (pow_dvd_pow _ h).trans ?_
  rw [u.rootPB_pow]
  exact (dvd_pow_self _ hp.out.ne_zero).trans (u.rootPB_pow_dvd 0)

end InvariantRoots

open InvariantRoots

/-- Scottish Book 3. A finite group acting by continuous automorphisms of a
perfectoid Tate ring has a perfectoid fixed ring, for the subspace topology.
The order of G need not be invertible, even in mixed characteristic. -/
theorem problem3 [Finite G] [IsUniformAddGroup A] (p : ℕ) [hp : Fact p.Prime]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A] :
    IsPerfectoidTateRing p (FixedPoints.subring A G) := by
  let := Fintype.ofFinite G
  let := IsPerfectoidTateRing.isUniform p (R := A)
  let := uniform_fixed (A := A) G
  let n := p ^ (multiplicity p (Fintype.card G) + 1)
  obtain ⟨π, hπ, hd⟩ := fixed_pseudo_exists (A := A) G p (p * n)
  rw [pow_mul] at hd
  have hu : IsUnit (π ^ p).val := by
    rw [Subring.coe_pow]
    exact hπ.isUnit.pow p
  have hdp : π ^ p ∣ (p : powerBoundedSubring (FixedPoints.subring A G)) := by
    apply dvd_of_pbMap_dvd G hu
    rw [map_pow, map_natCast]
    exact (dvd_pow_self _ (pow_ne_zero _ hp.out.ne_zero)).trans hd
  refine IsPerfectoidTateRing.of_surjective π hπ hdp fun x => ?_
  have huc : IsUnit (algebraMap (powerBoundedSubring A) A ((pbMap G π) ^ p)) := by
    rw [Algebra.algebraMap_ofSubring, ← map_pow]
    exact pbMap_unit G hu
  obtain ⟨z,hz,hxz⟩ := invariant_root p G ((pbMap G π) ^ p) hd
    (fun _ {_} hm => (IsIntegrallyClosedIn.pow_dvd_pow_iff (A := A) hm huc).mp)
    IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (pbMap G x) (pbMap_fixed G x)
  refine ⟨pbFixed G z hz, dvd_of_pbMap_dvd G hu ?_⟩
  rw [map_sub, map_pow, map_pow, pbMap_pbFixed]
  exact hxz

end
end LocalPerfectoid.ScottishBook
