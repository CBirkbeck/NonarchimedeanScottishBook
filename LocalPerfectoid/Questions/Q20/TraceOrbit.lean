module
public import LocalPerfectoid.Questions.Q20.PrimeOrbit

/-! # Centering trace on prime-to-p orbits -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

variable {B : Type} [CommRing B] (G : Type) [Group G] [Finite G] [MulSemiringAction G B]

local instance orbitFinite (x : B) : Finite (MulAction.orbit G x) :=
  Set.finite_range (fun g : G ↦ g • x)

/-- Distinct conjugates occur once each, including when p divides
the order of the stabilizer. -/
def orbitTrace (x : B) : B :=
  let _ := Fintype.ofFinite (MulAction.orbit G x)
  ∑ z : MulAction.orbit G x, z.val

theorem orbitTrace_fixed (x : B) (g : G) : g • orbitTrace G x = orbitTrace G x := by
  let _ := Fintype.ofFinite (MulAction.orbit G x)
  unfold orbitTrace
  dsimp only
  rw [Finset.smul_sum]
  exact Equiv.sum_comp (MulAction.toPerm g) (fun z : MulAction.orbit G x ↦ z.val)

omit [Finite G] in
private def translateOrbit (x a : B) (ha : ∀ g : G, g • a = a) :
    MulAction.orbit G x ≃ MulAction.orbit G (x - a) where
  toFun z := ⟨z.val - a, by
    obtain ⟨g, hg⟩ := z.property
    change g • x = z.val at hg
    exact ⟨g, by dsimp only; rw [smul_sub, ha, hg]⟩⟩
  invFun z := ⟨z.val + a, by
    obtain ⟨g, hg⟩ := z.property
    change g • (x - a) = z.val at hg
    rw [smul_sub, ha] at hg
    exact ⟨g, by rw [← hg, sub_add_cancel]⟩⟩
  left_inv _ := Subtype.ext (sub_add_cancel _ _)
  right_inv _ := Subtype.ext (add_sub_cancel_right _ _)
theorem orbitTrace_sub (x a : B) (ha : ∀ g : G, g • a = a) :
    orbitTrace G (x - a) = orbitTrace G x - ((MulAction.orbit G x).ncard : B) * a := by
  let _ := Fintype.ofFinite (MulAction.orbit G x)
  let _ := Fintype.ofFinite (MulAction.orbit G (x - a))
  unfold orbitTrace
  dsimp only
  rw [← Equiv.sum_comp (translateOrbit G x a ha)]
  change ∑ z : MulAction.orbit G x, (z.val - a) = _
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

omit [Finite G] in
theorem orbit_ncard_sub (x a : B) (ha : ∀ g : G, g • a = a) :
    (MulAction.orbit G (x - a)).ncard = (MulAction.orbit G x).ncard := by
  simpa only [Nat.card_coe_set_eq] using (Nat.card_congr (translateOrbit G x a ha)).symm

variable {G}
variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [Algebra A B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] (hi : Injective (algebraMap A B))

local notation "S" => powerBoundedSubring A
local notation "T" => plus A B
local notation "j" => algebraMap (powerBoundedSubring A) (plus A B)

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
include hi in
theorem orbitTrace_mem (x : T) : ∃ a : S, (j a).val = orbitTrace G x.val := by
  obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G)
    (orbitTrace G x.val) (orbitTrace_fixed G x.val)
  have hint : orbitTrace G x.val ∈ plus A B := by
    let _ := Fintype.ofFinite (MulAction.orbit G x.val)
    apply Subalgebra.sum_mem
    intro z _
    obtain ⟨g, hg⟩ := z.property
    rw [← hg]
    exact (Tame.action (MulSemiringAction.toAlgHom A B g) x).property
  have hi' : IsIntegral (S) a := IsIntegral.tower_bot hi (by rw [ha]; exact hint)
  obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hi'
  exact ⟨c, (congrArg (algebraMap A B) hc).trans ha⟩

variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

include hi in
theorem centered (x : T) (hx : ¬ p ∣ (MulAction.orbit G x.val).ncard) :
    ∃ a : S, orbitTrace G (x - j a).val = 0 := by
  have : IsIntegralPerfectoid p (S) :=
    (isRingOfIntegralElements_powerBoundedSubring A).isIntegralPerfectoid
  obtain ⟨b, hb⟩ := orbitTrace_mem (G := G) hi x
  let m := (MulAction.orbit G x.val).ncard
  have hm : 0 < m := by
    unfold m
    rw [← MulAction.index_stabilizer]
    exact Subgroup.index_pos
  have hu : IsUnit (m : S) := Tame.unit_order hm (hp.out.coprime_iff_not_dvd.mpr hx).symm
  obtain ⟨a, ha⟩ := (show (m : S) ∣ b from hu.dvd)
  refine ⟨a, ?_⟩
  rw [Subalgebra.coe_sub, orbitTrace_sub G x.val (j a).val (fun g ↦ smul_algebraMap g (a : A)),
    ← hb, ha, map_mul, map_natCast, Subalgebra.coe_mul,
    show ((m : T) : B) = (m : B) from map_natCast (T).val m]
  exact sub_self _

variable [Algebra.IsIntegral A B]

include hi
/-- Distinct-conjugate trace zero and prime-to-p orbit size may be
imposed simultaneously, even for wildly ramified actions. -/
theorem perfectoid_iff_trace_zero (hs : SwanSeminormal B) (w : powerBoundedSubring A)
    (hw : IsPseudoUniformizer (w : A)) (v : PseudoUniformizerRoots p A) :
    PerfectoidCompletion B w p hw ↔
      ∀ x : T, ¬ p ∣ (MulAction.orbit G x.val).ncard → orbitTrace G x.val = 0 →
        ∃ y : T, parameter B (v.rootPB 0) ^ p ∣ x - y ^
        (p ^ ((Nat.card G).factorization p + 1)) := by
  rw [perfectoid_iff_prime_orbits (G := G) hi hs w hw v]
  refine ⟨fun h x hx _ ↦ h x hx, fun h x hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := centered hi x hx
  have hx' : ¬ p ∣ (MulAction.orbit G (x - j a).val).ncard := by
    rw [Subalgebra.coe_sub, orbit_ncard_sub G x.val (j a).val (fun g ↦ smul_algebraMap g (a : A))]
    exact hx
  obtain ⟨y, hy⟩ := h (x - j a) hx' ha
  let k := (Nat.card G).factorization p + 1
  have : IsIntegralPerfectoid p (S) :=
    (isRingOfIntegralElements_powerBoundedSubring A).isIntegralPerfectoid
  obtain ⟨b, hb⟩ := deep_roots (IsIntegralPerfectoid.exists_natCast_dvd_sub_pow (p := p)) a k
  have hd : parameter B (v.rootPB 0) ^ p ∣ (p : T) := by
    simpa only [parameter, map_natCast, map_pow] using map_dvd (j) (v.rootPB_pow_dvd 0)
  have hb' := map_dvd (j) hb
  rw [map_natCast, map_sub, map_pow] at hb'
  refine ⟨y + j b, ?_⟩
  obtain ⟨r, hr⟩ := (Commute.all y (j b)).exists_add_pow_prime_pow_eq hp.out k
  change _ ∣ x - (y + j b) ^ (p ^ k)
  rw [hr, ← sub_sub, mul_assoc, mul_assoc, dvd_sub_left (hd.trans (dvd_mul_right _ _))]
  convert dvd_add hy (hd.trans hb') using 1
  dsimp [k]
  ring

end ScottishTwenty.Solvable
end
