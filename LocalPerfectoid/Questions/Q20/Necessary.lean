module

public import TauCeti.RingTheory.Huber.UnitGroup
public import TauCeti.RingTheory.Huber.Completion.Uniform
public import TauCeti.RingTheory.Perfectoid.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.SimpleModule.Basic

/-! # A necessary algebraic condition on the separated completion

Suppose the separated completion of a finite Tate algebra for the module
topology is perfectoid. Then the relative module of differentials vanishes,
even if the original algebra is not separated.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace Topology

section

variable (p : ℕ) [Fact p.Prime]
  (B : Type) [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [IsTateRing B] [IsPerfectoidTateRing p (Completion B)]

/-- A power-bounded element is arbitrarily close to a p-th power plus a multiple
of p, with both the root and the coefficient of p power-bounded. -/
theorem closure_frobenius (z : B) (hz : z ∈ powerBoundedSubring B) :
    z ∈ closure {t : B | ∃ y ∈ powerBoundedSubring B, ∃ h ∈ powerBoundedSubring B,
      y ^ p + p • h = t} := by
  let S := powerBoundedSubring B
  let T := powerBoundedSubring (Completion B)
  let j : B →+* Completion B := Completion.coeRingHom
  have hj : IsInducing j := (Completion.isUniformInducing_coe B).isInducing
  have hc : closure (j '' (S : Set B)) = T := by
    rw [← Subring.coe_map, ← Subring.topologicalClosure_coe]
    exact congrArg SetLike.coe topologicalClosure_map_coeRingHom_powerBoundedSubring
  have h : j z ∈ T := mem_powerBoundedSubring.mpr
    (isPowerBounded_completion_coe_iff.mpr (mem_powerBoundedSubring.mp hz))
  obtain ⟨y, u, hu⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) ⟨j z, h⟩
  have he : j z = y.val ^ p + p • u.val := by
    have hu' := congrArg T.subtype hu
    rw [map_sub, map_pow, map_mul, map_natCast] at hu'
    rw [nsmul_eq_mul, add_comm]
    exact sub_eq_iff_eq_add.mp hu'
  let f : Completion B × Completion B → Completion B := fun a ↦ a.1 ^ p + p • a.2
  have hm : (y.val, u.val) ∈ closure ((j '' (S : Set B)) ×ˢ (j '' (S : Set B))) := by
    rw [closure_prod_eq, hc]
    exact ⟨y.property, u.property⟩
  have hf : Continuous f := by unfold f; fun_prop
  rw [hj.closure_eq_preimage_closure_image, Set.mem_preimage, he]
  refine closure_mono ?_ (closure_subset_preimage_closure_image hf hm)
  rintro _ ⟨⟨a, b⟩, ⟨⟨r, hr, rfl⟩, ⟨s, hs, rfl⟩⟩, rfl⟩
  exact ⟨_, ⟨r, hr, s, hs, rfl⟩, by simp [f]⟩

section Pairing

variable {B}
variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsTateRing A] [Algebra A B] [Module.Finite A B] [IsModuleTopology A B]
  {N : Type} [AddCommGroup N] [TopologicalSpace N]
  [T2Space N] [NonarchimedeanAddGroup N] [Module A N] [IsModuleTopology A N]

omit [IsTateRing A] in
include p in
private theorem pairing_zero_of_power
    (F : B →ₗ[A] B →ₗ[A] N)
    (hF : ∀ x y, F x (y ^ p) = p • F (x * y ^ (p - 1)) y)
    (x : B) (hx : x ∈ powerBoundedSubring B)
    (z : B) (hz : z ∈ powerBoundedSubring B) : F x z = 0 := by
  have hc := IsModuleTopology.continuous_bilinear_of_finite_left F
  have hn : IsTopologicallyNilpotent (p : B) := by
    change Filter.Tendsto (fun n : ℕ ↦ (p : B) ^ n) _ (𝓝 0)
    rw [(Completion.isUniformInducing_coe B).isInducing.tendsto_nhds_iff]
    change Filter.Tendsto ((Completion.coeRingHom : B →+* Completion B) ∘ _) _
      (𝓝 (Completion.coeRingHom (0 : B)))
    simp only [Function.comp_def, map_pow, map_natCast, map_zero]
    exact IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p
  have : IsUniform B := isUniform_completion_iff.mp (IsPerfectoidTateRing.isUniform p)
  have hb : Huber.IsBounded (powerBoundedSubring B : Set B) :=
    IsUniform.isBounded_powerBoundedSubring
  by_contra hd
  obtain ⟨U, hU⟩ := NonarchimedeanAddGroup.is_nonarchimedean ({F x z}ᶜ : Set N)
    (isClosed_singleton.isOpen_compl.mem_nhds (by simpa using Ne.symm hd))
  let P : ℕ → Prop := fun k ↦ ∀ a ∈ powerBoundedSubring B, ∀ b ∈ powerBoundedSubring B,
    p ^ k • F a b ∈ U
  have hind : ∀ k, P (k + 1) → P k := by
    intro k ih a ha b hb
    have ht : Continuous (fun y ↦ p ^ k • F a y) :=
      (show Continuous (fun y ↦ F a y) from
        hc.comp ((continuous_const (y := a)).prodMk continuous_id)).const_smul (p ^ k)
    refine closure_minimal ?_ (U.isClosed.preimage ht) (closure_frobenius p B b hb)
    rintro _ ⟨y, hy, t, ht, rfl⟩
    simp only [Set.mem_preimage, SetLike.mem_coe, map_add, hF, map_nsmul, smul_add,
      smul_smul, ← pow_succ]
    exact U.add_mem (ih _ (Subring.mul_mem _ ha (Subring.pow_mem _ hy _)) _ hy) (ih _ ha _ ht)
  have hs : ∃ k, P k := by
    have hv : (fun ab : B × B ↦ F ab.1 ab.2) ⁻¹' (U : Set N) ∈ 𝓝 ((0 : B), (0 : B)) :=
      hc.continuousAt (U.isOpen.mem_nhds (by simp))
    obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp hv
    obtain ⟨n, hn'⟩ := hb.exists_pow_mul_subset hn hV
    obtain ⟨m, hm⟩ := hb.exists_pow_mul_subset hn hW
    refine ⟨n + m, fun a ha b hb ↦ ?_⟩
    have he : F ((p : B) ^ n * a) ((p : B) ^ m * b) ∈ U :=
      hVW (a := (_, _)) ⟨hn' ⟨_, rfl, _, ha, rfl⟩, hm ⟨_, rfl, _, hb, rfl⟩⟩
    simpa only [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, LinearMap.smul_apply, smul_smul,
      pow_add, mul_comm (p ^ m) (p ^ n)] using he
  obtain ⟨k, hk⟩ := hs
  have h0 : P 0 := by
    induction k with
    | zero => exact hk
    | succ k ih => exact ih (hind k hk)
  exact hU (show F x z ∈ U by simpa using h0 x hx z hz) rfl

include p in
private theorem pairing_zero
    (F : B →ₗ[A] B →ₗ[A] N)
    (hF : ∀ x y, F x (y ^ p) = p • F (x * y ^ (p - 1)) y)
    (x z : B) : F x z = 0 := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have hb := (hπ.map (continuous_algebraMap A B)).isTopologicallyNilpotent
  have hscale (u : B) : ∃ m : ℕ, (π ^ m) • u ∈ powerBoundedSubring B := by
    obtain ⟨m, hm⟩ := (isBounded_singleton u).exists_pow_mul_subset hb
      ((isOpen_powerBoundedSubring B).mem_nhds (Subring.zero_mem _))
    refine ⟨m, ?_⟩
    rw [Algebra.smul_def, map_pow]
    exact hm ⟨_, rfl, _, rfl, rfl⟩
  obtain ⟨m, hm⟩ := hscale x
  obtain ⟨n, hn⟩ := hscale z
  have h := pairing_zero_of_power p F hF _ hm _ hn
  rw [map_smul F, LinearMap.smul_apply, map_smul, (hπ.isUnit.pow m).smul_eq_zero,
    (hπ.isUnit.pow n).smul_eq_zero] at h
  exact h

include p in
private theorem vanishing (L : Ω[B⁄A] →ₗ[A] N) (t : Ω[B⁄A]) : L t = 0 := by
  let D := KaehlerDifferential.D A B
  let F : B →ₗ[A] B →ₗ[A] N := LinearMap.mk₂ A (fun x y ↦ L (x • D y))
    (by intros; rw [add_smul, map_add])
    (by intros; rw [smul_assoc, map_smul])
    (by intros; rw [map_add, smul_add, map_add])
    (by intros; rw [D.map_smul, smul_comm, map_smul])
  have hF (x y : B) : F x (y ^ p) = p • F (x * y ^ (p - 1)) y := by
    change L (x • D (y ^ p)) = p • L ((x * y ^ (p - 1)) • D y)
    rw [D.leibniz_pow, smul_comm x p, map_nsmul, mul_smul]
  have ht : t ∈ Submodule.span B (Set.range D) :=
    (KaehlerDifferential.span_range_derivation A B).ge (Submodule.mem_top)
  suffices ∀ b : B, L (b • t) = 0 by simpa using this 1
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    exact fun b ↦ pairing_zero p F hF b y
  | zero => simp
  | add x y _ _ hx hy => intro b; rw [smul_add, map_add, hx, hy, zero_add]
  | smul a x _ hx => intro b; rw [← mul_smul, hx]

end Pairing

end

variable (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A]
  [IsTateRing A] [CompleteSpace A] [T2Space A]
  (B : Type) [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [IsTateRing B] [IsPerfectoidTateRing p (Completion B)]
  [Algebra A B] [Module.Finite A B]
  [IsModuleTopology A B]

include p in
/-- A finite algebra with perfectoid separated module completion must be
unramified, without any separatedness or presentation assumption. -/
theorem unramified_of_completion : Algebra.FormallyUnramified A B := by
  constructor
  by_contra! h
  let M := Ω[B⁄A]
  have : Module.Finite A M := Module.Finite.trans B _
  have : IsCoatomic (Submodule A M) := CompleteLattice.coatomic_of_top_compact
    ((Submodule.fg_iff_compact _).mp Module.Finite.fg_top)
  obtain ⟨L, hL, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule A M)).resolve_left bot_ne_top
  obtain ⟨q, hq, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isCoatom.mpr hL)
  have : IsClosed (q : Set A) := isClosed_of_isMaximal q
  let f : M →ₗ[A] A ⧸ q := e.toLinearMap.comp L.mkQ
  obtain ⟨v, hv⟩ := e.surjective.comp L.mkQ_surjective 1
  exact one_ne_zero ((show f v = 1 from hv).symm.trans (vanishing p f v))

include p in
/-- In particular all algebraic fibres are reduced, including those at
prime ideals which need not be closed. -/
theorem reduced_fiber_of_completion (q : Ideal A) [q.IsPrime] : IsReduced (q.Fiber B) := by
  have := unramified_of_completion p A B
  exact Algebra.FormallyUnramified.isReduced_of_field q.ResidueField _

end ScottishTwenty.Ordinary
end
