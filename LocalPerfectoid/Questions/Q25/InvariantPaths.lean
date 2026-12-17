module
public import LocalPerfectoid.Questions.Q25.Paths

/-! # Return maps on completely invariant affinoid charts -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Function Topology TopologicalSpace
open ScottishTwentyOne.Tilde

variable {X U Y : Type} [TopologicalSpace X] [TopologicalSpace U] [TopologicalSpace Y]

/-- Point paths of a self-map with the topology inherited from the product. -/
def Paths (F : X → X) : Set (ℕ → X) := {x | ∀ n, F (x (n + 1)) = x n}

variable (F : X → X)
omit [TopologicalSpace X] in
theorem rewind (x : Paths F) (i j : ℕ) (h : i ≤ j) : F^[j - i] (x.val j) = x.val i := by
  induction j, h using Nat.le_induction with
  | base => rw [Nat.sub_self, Function.iterate_zero_apply]
  | succ j hj ih =>
    rw [Nat.succ_sub hj, Function.iterate_succ_apply, x.property, ih]

omit [TopologicalSpace X] in
private lemma depth {m : ℕ} (hm : 0 < m) (j : ℕ) : j ≤ m * j := Nat.le_mul_of_pos_left _ hm

omit [TopologicalSpace X] in
private lemma down (m : ℕ) (x : Paths F) (i : ℕ) :
    F^[m] (x.val (m * (i + 1))) = x.val (m * i) := by
  have h := rewind F x (m * i) (m * (i + 1)) (Nat.mul_le_mul_left m (Nat.le_succ i))
  simpa only [Nat.mul_succ, Nat.add_sub_cancel_left] using h

omit [TopologicalSpace X] in
private lemma up {m : ℕ} (hm : 0 < m) (x : Paths F^[m]) (i : ℕ) :
    F (F^[m * (i + 1) - (i + 1)] (x.val (i + 1))) = F^[m * i - i] (x.val i) := by
  have hi := depth hm i
  rw [← Function.iterate_succ_apply' F, show (m * (i + 1) - (i + 1)).succ = (m * i - i) + m by
    rw [Nat.mul_succ]; omega, Function.iterate_add_apply, x.property]

/-- Sampling at positive stride preserves the full inverse-limit topology,
including in the non-Hausdorff case. -/
theorem sample (hF : Continuous F) (m : ℕ) (hm : 0 < m) :
    ∃ E : Paths F ≃ₜ Paths F^[m], ∀ x i, (E x).val i = x.val (m * i) := by
  refine ⟨{
    toFun x := ⟨fun i ↦ x.val (m * i), down F m x⟩
    invFun x := ⟨fun i ↦ F^[m * i - i] (x.val i), up F hm x⟩
    left_inv x := Subtype.ext (funext fun i ↦ rewind F x i (m * i) (depth hm i))
    right_inv x := Subtype.ext (funext fun i ↦ by
      change F^[m * (m * i) - m * i] (x.val (m * i)) = x.val i
      rw [← Nat.mul_sub, Function.iterate_mul]
      exact rewind _ x i _ (depth hm i))
    continuous_toFun := Continuous.subtype_mk (continuous_pi fun i ↦
      (continuous_apply (m * i)).comp
      (show Continuous (fun x : Paths F ↦ x.val) from continuous_subtypeVal)) _
    continuous_invFun := Continuous.subtype_mk (continuous_pi fun i ↦
      (hF.iterate (m * i - i)).comp
      ((continuous_apply i).comp
      (show Continuous (fun x : Paths F^[m] ↦ x.val) from continuous_subtypeVal))) _
  }, fun _ _ ↦ rfl⟩

variable (G : U → U) (j : U → X) (hj : IsEmbedding j)
    (hc : ∀ t, F (j t) = j (G t)) (hb : ∀ x, F x ∈ Set.range j → x ∈ Set.range j)
    (e : Y ≃ₜ Paths F)

include hb in
omit [TopologicalSpace U] [TopologicalSpace X] in
theorem all_levels (x : Paths F) (hx : x.val 0 ∈ Set.range j) :
    ∀ i, x.val i ∈ Set.range j := by
  intro i
  induction i with
  | zero => exact hx
  | succ i ih => exact hb _ (by rw [x.property]; exact ih)

include hj hb hc in
/-- Restricting to the inverse image of the chart at level zero recovers
the tower of return maps on that chart. -/
theorem path_restrict :
    ∃ E : {y : Y | (e y).val 0 ∈ Set.range j} ≃ₜ Paths G,
      ∀ y i, j ((E y).val i) = (e y.val).val i := by
  let D := {y : Y | (e y).val 0 ∈ Set.range j}
  choose t ht using fun (y : D) (i : ℕ) ↦ all_levels F j hb (e y.val) y.property i
  let f : D → Paths G := fun y ↦ ⟨t y, fun i ↦ hj.injective (by
    rw [← hc, ht, ht, (e y.val).property])⟩
  let g : Paths G → Paths F := fun x ↦ ⟨fun i ↦ j (x.val i), fun i ↦ by rw [hc, x.property]⟩
  let r : Paths G → D := fun x ↦ ⟨e.symm (g x), by
    change (e (e.symm (g x))).val 0 ∈ Set.range j
    rw [e.apply_symm_apply]; exact ⟨_, rfl⟩⟩
  have hf (y : D) : g (f y) = e y.val := Subtype.ext (funext (ht y))
  have hg (x : Paths G) : e (r x).val = g x := e.apply_symm_apply _
  have cf : Continuous f := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ hj.isInducing.continuous_iff.mpr ?_) _
    change Continuous (fun y : D ↦ j (t y i))
    simp_rw [ht]
    exact (continuous_apply i).comp (continuous_subtypeVal.comp
      (e.continuous.comp continuous_subtypeVal))
  have cg : Continuous g := Continuous.subtype_mk (continuous_pi fun i ↦
    hj.continuous.comp ((continuous_apply i).comp continuous_subtypeVal)) _
  have cr : Continuous r := Continuous.subtype_mk (e.symm.continuous.comp cg) _
  have hl (y : D) : r (f y) = y := Subtype.ext (e.injective ((hg _).trans (hf _)))
  have hr (x : Paths G) : f (r x) = x := by
    apply Subtype.ext
    funext i
    exact hj.injective (congrFun (congrArg Subtype.val ((hf _).trans (hg x))) i)
  exact ⟨⟨⟨f, r, hl, hr⟩, cf, cr⟩, ht⟩

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [IsTateRing A]
    (f : A →+* A) (hf : Continuous f)

/-- The point paths agree with the trajectories used by the affinoid criterion. -/
theorem affinoid_paths : Paths (pull f hf) = Isometric.compatible f := by
  ext x
  constructor
  · intro h i k hik
    have hpow (n : ℕ) (w : Space A) :
        ValuationSpectrum.comap (f ^ n) w.val = (((pull f hf)^[n]) w).val := by
      induction n generalizing w with
      | zero => rw [pow_zero,
                  Function.iterate_zero_apply]; exact congrFun ValuationSpectrum.comap_id _
      | succ n ih =>
        rw [pow_succ', Function.iterate_succ_apply, ← ih]
        rw [pull, spaComap_val, ValuationSpectrum.comap_comap]
        rfl
    rw [step, hpow]
    exact congrArg Subtype.val (rewind _ ⟨x, h⟩ i k hik)
  intro h i
  apply Subtype.ext
  rw [pull, spaComap_val]
  simpa only [step, Nat.add_sub_cancel_left, pow_one] using h i (i + 1) (Nat.le_succ i)

end ScottishTwentyFive.Eventual.Rigid
end
