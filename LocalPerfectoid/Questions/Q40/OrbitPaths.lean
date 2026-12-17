module

public import LocalPerfectoid.Questions.Q25.VaryingPaths
public import Mathlib.Topology.Maps.OpenQuotient

/-! # Finite orbit spaces commute with inverse sequences

There are no compactness or separation assumptions on the spaces. Shrinking
a neighbourhood of a path only uses the topology at finitely many indices.
-/

@[expose] public section
noncomputable section
namespace ScottishForty.Orbits
open Topology Filter Function ScottishTwentyFive.Eventual.Rigid

variable {X Y : ℕ → Type} {Z W : Type}
    (t : ∀ i j : ℕ, i ≤ j → X j → X i)
    (s : ∀ i j : ℕ, i ≤ j → Y j → Y i)

private theorem cylinder [∀ i, TopologicalSpace (X i)] [TopologicalSpace Z]
    (ht : ∀ i j h, Continuous (t i j h))
    (e : Z ≃ₜ CompatibleFamily t) {z : Z} {U : Set Z} (hU : U ∈ 𝓝 z) :
    ∃ n, ∃ V ∈ 𝓝 ((e z).val n), ∀ a, (e a).val n ∈ V → a ∈ U := by
  have h : e.symm ⁻¹' U ∈ 𝓝 (e z) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [e.symm_apply_apply])
  rw [nhds_subtype_eq_comap,mem_comap] at h
  obtain ⟨S,hS,hsub⟩ := h
  rw [nhds_pi,Filter.mem_pi] at hS
  obtain ⟨I,hI,V,hV,hVS⟩ := hS
  obtain ⟨n,hn⟩ := hI.bddAbove
  let T (i : I) := t i n (hn i.property)
  have hv : ∀ᶠ x in 𝓝 ((e z).val n), ∀ i : I, T i x ∈ V i := by
    have : Finite I := hI
    apply eventually_all.mpr
    intro i
    apply (ht _ _ _).continuousAt.preimage_mem_nhds
    rw [(e z).property]
    exact hV i
  refine ⟨n,_,hv,fun a ha ↦ ?_⟩
  have hmem : e a ∈ e.symm ⁻¹' U := hsub (Set.mem_preimage.mpr (hVS (by
    intro i hi
    have hi' := ha ⟨i,hi⟩
    unfold T at hi'
    rwa [(e a).property] at hi')))
  simpa using hmem

variable (G : Type) [Group G] [∀ n, MulAction G (X n)]
    (q : ∀ n, X n → Y n)
    (horb : ∀ i x y, q i x = q i y ↔ x ∈ MulAction.orbit G y)

include horb in
private theorem lift_path
    (hQ : ∀ i, Surjective (q i))
    (hid : ∀ i x, t i i le_rfl x = x)
    (hcomp : ∀ i j (h : i ≤ j) x,
      t i (j+1) (Nat.le_succ_of_le h) x = t i j h (t j (j+1) (Nat.le_succ _) x))
    (hm : ∀ i j h (g : G) x, t i j h (g • x) = g • t i j h x)
    (hcomm : ∀ i j h x, q i (t i j h x) = s i j h (q j x))
    (y : CompatibleFamily s) :
    ∃ x : CompatibleFamily t, ∀ i, q i (x.val i) = y.val i := by
  let F (i : ℕ) := {x : X i // q i x = y.val i}
  have hs (i) (x : F i) : ∃ z : F (i+1), t i (i+1) (Nat.le_succ _) z.val = x.val := by
    obtain ⟨a,ha⟩ := hQ (i+1) (y.val (i+1))
    have he : q i x = q i (t i (i+1) (Nat.le_succ _) a) := by
      rw [x.property,hcomm,ha,y.property]
    obtain ⟨g,hg⟩ := (horb i _ _).mp he
    refine ⟨⟨g • a,((horb _ _ _).mpr ⟨g,rfl⟩).trans ha⟩,?_⟩
    exact (hm _ _ _ g a).trans hg
  choose b hb using hs
  obtain ⟨a,ha⟩ := hQ 0 (y.val 0)
  let x : ∀ i, F i := Nat.rec (motive := F) ⟨a,ha⟩ b
  have hx (i j) (h : i ≤ j) : t i j h (x j).val = (x i).val := by
    induction j, h using Nat.le_induction with
    | base => exact hid _ _
    | succ j h ih =>
      rw [hcomp _ _ h]
      exact (congrArg (t i j h) (hb j (x j))).trans ih
  exact ⟨⟨fun i ↦ (x i).val,hx⟩,fun i ↦ (x i).property⟩

variable [Finite G] [MulAction G Z]
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    [TopologicalSpace Z] [TopologicalSpace W]
    (e : Z ≃ₜ CompatibleFamily t)
    (heq : ∀ (g : G) (z : Z) i, (e (g • z)).val i = g • (e z).val i)

include horb heq in
omit [∀ i, TopologicalSpace (Y i)] in
private theorem one_orbit (a b : Z)
    (h : ∀ i, q i ((e a).val i) = q i ((e b).val i)) :
    a ∈ MulAction.orbit G b := by
  by_contra hn
  have hne (g : G) : ∃ i, (e (g • b)).val i ≠ (e a).val i := by
    by_contra! h'
    exact hn ⟨g,e.injective (Subtype.ext (funext h'))⟩
  choose i hi using hne
  obtain ⟨n,hn⟩ := (Set.finite_range i).bddAbove
  obtain ⟨g,hg⟩ := (horb _ _ _).mp (h n)
  have hg' : (e (g • b)).val n = (e a).val n := (heq g b n).trans hg
  have hh := congrArg (t (i g) n (hn (Set.mem_range_self g))) hg'
  rw [(e (g • b)).property,(e a).property] at hh
  exact hi g hh

variable (q₀ : Z → W) (h₀ : IsOpenQuotientMap q₀)
    (h₀' : ∀ a b, q₀ a = q₀ b ↔ a ∈ MulAction.orbit G b)
    (hQ : ∀ i, IsOpenQuotientMap (q i))

include horb heq h₀ h₀' hQ in
omit [Finite G] in
private theorem open_paths
    (ht : ∀ i j h, Continuous (t i j h))
    (F : W → CompatibleFamily s) (hf : Surjective F)
    (h : ∀ x i, (F (q₀ x)).val i = q i ((e x).val i)) :
    IsOpenMap F := by
  rw [isOpenMap_iff_nhds_le]
  intro w
  obtain ⟨z,rfl⟩ := h₀.surjective w
  intro U hU
  obtain ⟨n,V,hV,hV'⟩ := cylinder t ht e
    (h₀.continuous.continuousAt.preimage_mem_nhds (mem_map.mp hU))
  have hN : q n '' V ∈ 𝓝 ((F (q₀ z)).val n) := by
    rw [h]
    exact (hQ n).isOpenMap.image_mem_nhds hV
  have hc : Continuous (fun y : CompatibleFamily s ↦ y.val n) :=
    (continuous_apply n).comp continuous_subtypeVal
  refine mem_of_superset (hc.continuousAt.preimage_mem_nhds hN) ?_
  intro y hy
  obtain ⟨w,rfl⟩ := hf y
  obtain ⟨x,rfl⟩ := h₀.surjective w
  obtain ⟨a,ha,ha'⟩ := hy
  obtain ⟨g,hg⟩ := (horb n a _).mp (ha'.trans (h x n))
  have hx : F (q₀ (g • x)) ∈ U := hV' (g • x) (by rw [(heq g x n).trans hg];exact ha)
  rwa [(h₀' _ _).mpr ⟨g,rfl⟩] at hx

include horb heq h₀ h₀' hQ in
/-- A finite quotient of an inverse sequence is the inverse limit of the quotients.
Only equivariance and the quotient conditions are required of the orbit maps. -/
theorem descent
    (ht : ∀ i j h, Continuous (t i j h))
    (hid : ∀ i x, t i i le_rfl x = x)
    (hcomp : ∀ i j (h : i ≤ j) x,
      t i (j+1) (Nat.le_succ_of_le h) x = t i j h (t j (j+1) (Nat.le_succ _) x))
    (hm : ∀ i j h (g : G) x, t i j h (g • x) = g • t i j h x)
    (hcomm : ∀ i j h x, q i (t i j h x) = s i j h (q j x))
    (r : ∀ i, W → Y i)
    (hr : ∀ x i, r i (q₀ x) = q i ((e x).val i)) :
    ∃ a : W ≃ₜ CompatibleFamily s, ∀ w i, (a w).val i = r i w := by
  have hr' (w : W) : (fun i ↦ r i w) ∈ CompatibleFamily s := by
    obtain ⟨x,rfl⟩ := h₀.surjective w
    intro i j h
    dsimp only
    rw [hr,hr,← hcomm,(e x).property]
  let F : W → CompatibleFamily s := fun w ↦ ⟨_,hr' w⟩
  have hF : ∀ x i, (F (q₀ x)).val i = q i ((e x).val i) := hr
  have hi : Injective F := by
    intro a b
    obtain ⟨x,rfl⟩ := h₀.surjective a
    obtain ⟨y,rfl⟩ := h₀.surjective b
    intro H
    apply (h₀' _ _).mpr
    apply one_orbit t G q horb e heq
    intro i
    rw [←hF,←hF,H]
  have hs : Surjective F := by
    intro y
    obtain ⟨x,hx⟩ := lift_path t s G q horb (fun i ↦ (hQ i).surjective) hid hcomp hm hcomm y
    refine ⟨q₀ (e.symm x),Subtype.ext (funext fun i ↦ ?_)⟩
    rw [hF,e.apply_symm_apply,hx]
  have hc : Continuous F := by
    apply h₀.continuous_comp_iff.mp
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    change Continuous (fun a ↦ (F (q₀ a)).val i)
    simp only [hF]
    exact (hQ i).continuous.comp ((continuous_apply i).comp
      (continuous_subtypeVal.comp e.continuous))
  have ho := open_paths t s G q horb e heq q₀ h₀ h₀' hQ ht F hs hF
  exact ⟨(Equiv.ofBijective F ⟨hi,hs⟩).toHomeomorphOfContinuousOpen hc ho,fun _ _ ↦ rfl⟩

end ScottishForty.Orbits
end
