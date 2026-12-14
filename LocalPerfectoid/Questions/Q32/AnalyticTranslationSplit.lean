module

public import TauCeti.RingTheory.Perfectoid.RationalLocalization.CharP
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.StableUniform
public import TauCeti.RingTheory.Huber.Perfect

/-!
# Stable uniformity from a continuous splitting of Frobenius

A continuous additive splitting of Frobenius which is linear for the
Frobenius-twisted module structure extends to each rational chart.
The key point in the continuity proof is that only finitely many products
of fractions need testing, by reducing their exponents modulo p.
-/

@[expose] public section

noncomputable section

namespace LocalPerfectoid.ScottishBook
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Localization
open UniformSpace Filter Topology
open scoped Pointwise

/-- A Frobenius splitting with respect to the given topology. -/
structure Cartier (p : ℕ) (A : Type*) [CommRing A] [TopologicalSpace A] where
  op : A →+ A
  cont : Continuous op
  one : op 1 = 1
  linear : ∀ a b, op (a ^ p * b) = a * op b

namespace Cartier
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [TopologicalSpace A]
  (F : Cartier p A)

omit [Fact p.Prime] in
theorem retract (x : A) : F.op (x ^ p) = x := by
  simpa only [F.one, mul_one] using F.linear x 1

section Algebraic

variable (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]

omit [TopologicalSpace A] in
theorem repr (x : S) :
    ∃ (n : ℕ) (a : A), x * (algebraMap A S s ^ n) ^ p = algebraMap A S a := by
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj s x
  refine ⟨n, a * s ^ (n * p - n), ?_⟩
  rw [map_mul, map_pow, ← ha, ← pow_mul, mul_assoc, ← pow_add,
    Nat.add_sub_of_le (Nat.le_mul_of_pos_right n (Fact.out : p.Prime).pos)]

include s in
private theorem respects {a b : A} (e : algebraMap A S a = algebraMap A S b) :
    algebraMap A S (F.op a) = algebraMap A S (F.op b) := by
  obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq s e
  have h : (s ^ n) ^ p * a = (s ^ n) ^ p * b := by
    have hp := Nat.le_mul_of_pos_right n (Fact.out : p.Prime).pos
    rw [← pow_mul, ← Nat.sub_add_cancel hp, pow_add, mul_assoc, hn, mul_assoc]
  apply ((IsLocalization.Away.algebraMap_isUnit (S := S) s).pow n).mul_left_cancel
  rw [← map_pow, ← map_mul, ← map_mul, ← F.linear, ← F.linear, h]

/-- Formula on the algebraic localisation with denominator cleared to a pth power. -/
def localOp (x : S) : S :=
  algebraMap A S (F.op (Fst x)) * (IsLocalization.Away.invSelf s : S) ^ (repr (p := p) s S x).choose
where
  Fst (x : S) := (repr (p := p) s S x).choose_spec.choose

private theorem localOp_mul (x : S) {n : ℕ} {a : A}
    (h : x * (algebraMap A S s ^ n) ^ p = algebraMap A S a) :
    F.localOp s S x * algebraMap A S s ^ n = algebraMap A S (F.op a) := by
  obtain ⟨m,b,hm,hm'⟩ : ∃ (m : ℕ) (b : A),
      x * (algebraMap A S s ^ m) ^ p = algebraMap A S b ∧
      F.localOp s S x = algebraMap A S (F.op b) * (IsLocalization.Away.invSelf s : S) ^ m :=
    ⟨_,_,(repr (p := p) s S x).choose_spec.choose_spec,rfl⟩
  have he : algebraMap A S ((s ^ n) ^ p * b) = algebraMap A S ((s ^ m) ^ p * a) := by
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, ← hm, ← h]
    ring
  have hh := F.respects s S he
  rw [F.linear, F.linear, map_mul, map_mul, map_pow, map_pow] at hh
  apply ((IsLocalization.Away.algebraMap_isUnit (S := S) s).pow m).mul_left_cancel
  rw [hm', ← hh]
  calc
    _ = (algebraMap A S s * (IsLocalization.Away.invSelf s : S)) ^ m *
        (algebraMap A S s ^ n * algebraMap A S (F.op b)) := by rw [mul_pow]; ring
    _ = _ := by rw [IsLocalization.Away.mul_invSelf, one_pow, one_mul]

def away : S →+ S where
  toFun := F.localOp s S
  map_zero' := by
    simpa using F.localOp_mul s S 0 (n := 0) (a := 0) (by simp)
  map_add' x y := by
    obtain ⟨n,a,ha⟩ := repr (p := p) s S x
    obtain ⟨m,b,hb⟩ := repr (p := p) s S y
    have he : (x+y) * (algebraMap A S s ^ (n+m)) ^ p =
        algebraMap A S ((s^m)^p*a + (s^n)^p*b) := by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, ← ha, ← hb,
        pow_add, mul_pow, add_mul]
      congr 1 <;> ring
    apply ((IsLocalization.Away.algebraMap_isUnit (S := S) s).pow (n+m)).mul_right_cancel
    rw [F.localOp_mul s S _ he, map_add, F.linear, F.linear, map_add, map_mul, map_mul,
      map_pow, map_pow, ← F.localOp_mul s S _ ha, ← F.localOp_mul s S _ hb, pow_add, add_mul]
    congr 1 <;> ring

theorem away_mul (x : S) {n : ℕ} {a : A}
    (h : x * (algebraMap A S s ^ n) ^ p = algebraMap A S a) :
    F.away s S x * algebraMap A S s ^ n = algebraMap A S (F.op a) :=
  F.localOp_mul s S x h

theorem away_algebraMap (a : A) :
    F.away s S (algebraMap A S a) = algebraMap A S (F.op a) := by
  simpa using F.away_mul s S (algebraMap A S a) (n := 0) (a := a) (by simp)

theorem away_linear (x y : S) : F.away s S (x ^ p * y) = x * F.away s S y := by
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj s x
  obtain ⟨m,b,hb⟩ := repr (p := p) s S y
  have he : x ^ p * y * (algebraMap A S s ^ (n+m)) ^ p = algebraMap A S (a ^ p * b) := by
    rw [map_mul, map_pow, ← ha, ← hb, pow_add, mul_pow, mul_pow]
    ring
  apply ((IsLocalization.Away.algebraMap_isUnit (S := S) s).pow (n+m)).mul_right_cancel
  rw [F.away_mul s S _ he, F.linear, map_mul, ← ha, ← F.away_mul s S _ hb, pow_add]
  ring

theorem away_retract (x : S) : F.away s S (x ^ p) = x := by
  have h : F.away s S 1 = 1 := by simpa [F.one] using F.away_algebraMap s S 1
  simpa [h] using F.away_linear s S x 1

end Algebraic


section Continuity

variable [IsTopologicalRing A] [IsTateRing A] (P : PairOfDefinition A) (T : Finset A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]

private theorem residual_products {R : Type*} [CommRing R] (D : Subring R)
    (U : Set R) (hU : U.Finite) (h : U ⊆ D) :
    ∃ V : Set R, V.Finite ∧ ∀ x ∈ Submonoid.closure U, ∃ y ∈ D, ∃ z ∈ V, x = y ^ p * z := by
  classical
  let I := hU.toFinset
  let μ := fun e : I → Fin p => ∏ i : I, i.val ^ (e i).val
  refine ⟨Set.range μ, Set.finite_range _, fun x hx => ?_⟩
  rw [show U = (I : Set R) by simp [I], Submonoid.mem_closure_finset] at hx
  obtain ⟨f,_,rfl⟩ := hx
  let e : I → Fin p := fun i => ⟨f i % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
  refine ⟨∏ i ∈ I, i ^ (f i / p),
    D.prod_mem (fun i hi => D.pow_mem (h (hU.mem_toFinset.mp hi)) _),
    μ e, ⟨e,rfl⟩, ?_⟩
  have hμ : μ e = ∏ i ∈ I, i ^ (f i % p) := Finset.prod_attach I (fun i => i ^ (f i % p))
  rw [hμ, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_add, Nat.div_add_mod']

omit [IsTateRing A] in
include s in
private theorem away_continuous_on_mul [TopologicalSpace S] [IsTopologicalRing S]
    (hc : Continuous (algebraMap A S)) (z : S) :
    Continuous (fun a => F.away s S (algebraMap A S a * z)) := by
  obtain ⟨n,b,hb⟩ := repr (p := p) s S z
  have he (a : A) : F.away s S (algebraMap A S a * z) =
      algebraMap A S (F.op (a * b)) * (IsLocalization.Away.invSelf s : S) ^ n := by
    apply ((IsLocalization.Away.algebraMap_isUnit (S := S) s).pow n).mul_right_cancel
    rw [mul_assoc _ ((IsLocalization.Away.invSelf s : S) ^ n), ← mul_pow, mul_comm
      (IsLocalization.Away.invSelf s), IsLocalization.Away.mul_invSelf, one_pow, mul_one]
    apply F.away_mul
    rw [mul_assoc, hb, map_mul]
  simp_rw [he]
  exact (hc.comp (F.cont.comp (continuous_id.mul continuous_const))).mul continuous_const

theorem away_continuous (hden : P.HasDenominatorPower T s S) :
    letI := P.locUniformSpace T s S hden
    Continuous (F.away s S) := by
  classical
  rw [P.locUniformSpace_toTopologicalSpace]
  let _ := P.locTopology T s S hden
  have _ := P.isTopologicalRing_locTopology T s S hden
  have _ := P.isHuberRing_locTopology T s S hden
  let i := algebraMap A S
  have hc : Continuous i := P.continuous_algebraMap_locTopology T s S hden
  let D := P.locSubring T s S
  let U := Set.range (fun t : (T : Set A) => (divBy (t : A) s : S))
  have hu : U ⊆ D := by
    rintro _ ⟨t,rfl⟩
    exact P.divBy_mem_locSubring T s S t.property
  obtain ⟨V,hV,hres⟩ := residual_products (p := p) D U (Set.finite_range _) hu
  have : Finite V := hV
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, tendsto_def]
  intro W hW
  obtain ⟨G,hG⟩ := NonarchimedeanAddGroup.is_nonarchimedean W hW
  have hD : Huber.IsBounded (D : Set S) := P.isBounded_locSubring T s S hden
  obtain ⟨N,hN,hNG⟩ := isBounded_iff.mp hD _ (G.isOpen.mem_nhds G.zero_mem)
  have hn : ∀ᶠ a in 𝓝 (0:A), ∀ z : V, F.away s S (i a * z.val) ∈ N := by
    refine eventually_all.mpr fun z => ?_
    have he := (F.away_continuous_on_mul s S hc z.val).continuousAt (x := (0:A))
    exact he.preimage_mem_nhds (by simpa only [map_zero, zero_mul] using hN)
  obtain ⟨π,hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨m,hm⟩ := P.isBounded_ringOfDefinition.exists_pow_mul_subset
    hπ.isTopologicallyNilpotent hn
  have hunit := (hπ.isUnit.map i).pow m
  have he : ∀ᶠ x in 𝓝 (0:S), ∃ y ∈ D, x = i (π ^ m) * y := by
    have ht : Tendsto (fun x : S => (hunit.unit⁻¹ : Sˣ).val * x) (𝓝 0) (𝓝 0) := by
      simpa only [Pi.mul_apply, id_eq, mul_zero] using! (continuous_const.mul continuous_id :
        Continuous (fun x : S => (hunit.unit⁻¹ : Sˣ).val * x)).tendsto 0
    have hd : (D : Set S) ∈ 𝓝 0 := (P.isOpen_locSubring T s S hden).mem_nhds D.zero_mem
    exact (ht.eventually (show ∀ᶠ y in 𝓝 (0:S), y ∈ D from hd)).mono fun x hx => ⟨_,hx,by
      rw [map_pow, ← mul_assoc, hunit.mul_val_inv, one_mul]⟩
  refine mem_of_superset he ?_
  rintro _ ⟨x,hx,rfl⟩
  apply hG
  have hx' : x ∈ Submodule.span P.ringOfDefinition
      (Submonoid.closure U : Set S) := by
    rw [← Algebra.adjoin_eq_span]
    unfold D at hx
    rwa [locSubring_eq_adjoin] at hx
  suffices ∀ a : P.ringOfDefinition, F.away s S (i (π^m * a.val) * x) ∈ G by
    simpa only [Subring.coe_one, mul_one] using! this 1
  clear hx
  induction hx' using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    intro a
    rw [mul_add, map_add]
    exact G.add_mem (hx a) (hy a)
  | smul a x _ hx =>
    intro b
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply P.ringOfDefinition A S,
      Algebra.algebraMap_ofSubsemiring_apply, ← mul_assoc, ← map_mul, mul_assoc]
    exact hx (b * a)
  | mem μ hμ =>
    intro a
    obtain ⟨y,hy,z,hz,rfl⟩ := hres μ hμ
    have hmem : F.away s S (i (π^m * a.val) * z) ∈ N :=
      hm (Set.mul_mem_mul rfl a.property) (⟨z,hz⟩ : V)
    rw [mul_left_comm, F.away_linear, mul_comm]
    exact hNG (Set.mul_mem_mul hmem hy)

end Continuity

/-- Uniformity requires only inverse continuity of the p-th power map at zero.
The inverse can be defined arbitrarily outside the p-th powers. -/
theorem uniform_of_root {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsTateRing R]
    (op : R → R) (hc : Continuous op) (h : ∀ x : R, op (x ^ p) = x) :
    IsUniform R := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := R)
  let B := P.ringOfDefinition
  have ho : (B : Set R) ∈ 𝓝 0 := P.isOpen_ringOfDefinition.mem_nhds B.zero_mem
  have hb : Huber.IsBounded (B : Set R) := P.isBounded_ringOfDefinition
  obtain ⟨⟨π,hπ⟩,hπ'⟩ := P.exists_isPseudoUniformizer
  have ht : IsTopologicallyNilpotent π := hπ'.isTopologicallyNilpotent
  have hu : IsUnit π := hπ'.isUnit
  have hp := (Fact.out : p.Prime).two_le
  have hz : op 0 = 0 := by simpa [zero_pow (Fact.out : p.Prime).ne_zero] using h 0
  have hv : op ⁻¹' B ∈ 𝓝 (0:R) := hc.continuousAt.preimage_mem_nhds (by rwa [hz])
  obtain ⟨c,hc'⟩ := hb.exists_pow_mul_subset ht hv
  have step (x : R) (hx : π ^ c * x ^ p ∈ B) : π ^ c * x ∈ B := by
    have he : (π ^ c * x) ^ p = π ^ c * (π ^ (c * (p - 2)) * (π ^ c * x ^ p)) := by
      obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hp
      rw [Nat.add_sub_cancel_left]
      ring
    rw [← h (π^c * x), he]
    exact hc' (Set.mul_mem_mul (Set.mem_singleton _) (B.mul_mem (B.pow_mem hπ _) hx))
  have iter (n : ℕ) : ∀ x : R, x ^ p ^ n ∈ B → π ^ c * x ∈ B := by
    induction n with
    | zero => exact fun x hx => B.mul_mem (B.pow_mem hπ _) (by simpa using hx)
    | succ n ih =>
      intro x hx
      apply step
      apply ih
      rwa [← pow_mul, ← pow_succ']
  refine isUniform_iff.mpr (((isBounded_singleton (hu.unit⁻¹ ^ (c + 1) : Rˣ).val).mul hb).subset
    fun x hx => ?_)
  obtain ⟨k,hk⟩ := (isPowerBounded_iff.mp hx).exists_pow_mul_subset ht ho
  have hk' : k ≤ p ^ k := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  have hy : π ^ c * (π * x) ∈ B := by
    apply iter k
    have he : (π * x) ^ p ^ k = π ^ (p ^ k - k) * (π ^ k * x ^ p ^ k) := by
      rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hk']
    rw [he]
    exact B.mul_mem (B.pow_mem hπ (p ^ k - k)) (hk (Set.mul_mem_mul rfl ⟨p ^ k,rfl⟩))
  refine Set.mem_mul.mpr ⟨_, rfl, _, hy, ?_⟩
  calc ((hu.unit⁻¹ ^ (c + 1) : Rˣ) : R) * (π ^ c * (π * x))
      = ((hu.unit⁻¹ : Rˣ) * π) ^ (c + 1) * x := by rw [Units.val_pow_eq_pow_val]; ring
    _ = x := by rw [hu.val_inv_mul, one_pow, one_mul]

include F in
/-- A continuous Frobenius splitting implies stable uniformity. -/
theorem stablyUniform [IsTopologicalRing A] [IsTateRing A] : IsStablyUniform A where
  isUniform_rationalLocalization P T s hT := by
    let S := Localization.Away s
    let hden := P.hasDenominatorPower_of_isOpen_span T s S hT
    let _ := P.locUniformSpace T s S hden
    have _ := P.isUniformAddGroup_locUniformSpace T s S hden
    have _ := P.isTopologicalRing_locUniformSpace T s S hden
    have _ := P.isTateRing_completion_locTopology_of_isTateRing T s S hden
    let f := F.away s S
    have hu : UniformContinuous f := uniformContinuous_addMonoidHom_of_continuous
      (F.away_continuous P T s S hden)
    refine uniform_of_root (p := p) (Completion.map f) Completion.continuous_map fun x => ?_
    refine Completion.induction_on x (isClosed_eq
      (Completion.continuous_map.comp (continuous_id.pow p)) continuous_id) ?_
    intro a
    change Completion.map (⇑f) (Completion.coeRingHom a ^ p) = (↑a : Completion S)
    rw [← map_pow, show Completion.coeRingHom (a ^ p) = (↑(a ^ p) : Completion S) from rfl,
      Completion.map_coe hu, F.away_retract]

end Cartier
end LocalPerfectoid.ScottishBook
