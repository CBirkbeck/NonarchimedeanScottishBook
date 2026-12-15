module

public import LocalPerfectoid.Questions.Q39.PowerSections
public import LocalPerfectoid.Questions.Q39.EvalGlobal
public import LocalPerfectoid.Questions.Q39.TupleEval

/-! # Tuple sections via the blowup of a power

The product denominator is an active coordinate on the power model.
Under the homeomorphism on special fibres the sections on the intersection
come from a single affine chart. Compare the two maps on sections by
uniqueness of evaluation before reduction.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Center.Fibre.Tuple
open CategoryTheory CategoryTheory.Limits TopologicalSpace TauCeti.Huber Inverse
open scoped Classical
variable {B : Type} [CommRing B] {R : Subring B} {π : R} {i : Model π}
    {α : Type} {f : α → R} (hf : ideal f = i.I) {k : ℕ}

variable [TopologicalSpace B] [IsTopologicalRing B] (hπ : IsPseudoUniformizer (π : B))
    (ho : IsOpen (R : Set B)) {n : ℕ} (hn : n ≠ 0)

include hπ ho in
theorem cover [Fintype α] [Nonempty α] : ⨆ a, U hf a = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a,ha,he⟩ := cover_generators hπ ho f hf x
  exact Opens.mem_iSup.mpr ⟨a,he⟩

include hπ ho hn in
theorem acyclic : Leray.acyclic (X := TopCat.of (Fibre i)) (U hf) (additiveSheaf n i) :=
  acyclic_intersection hπ ho hn (gen hf)

def productDen (t : Fin (k+1) → α) : (i.power k).I :=
  Model.tupleDen (fun a ↦ gen hf (t a))

theorem power_open (t : Fin (k+1) → α) :
    pullOpenSet hπ ho (i.power_le k) (V hf t) = chartOpen (productDen hf t) 1 :=
  power_tuple_pi hπ ho (fun a ↦ gen hf (t a))

include hπ ho hn in
theorem chart_bijective (d : i.I) (W : Opens (Fibre i)) (e : W = chartOpen d 1)
    (g : Fibre.Thick n d → sections n W)
    (hg : ∀ (z : C d) (y : W) (hy : (y.val.coord d).isSome),
      (g (reduceChart n d z)).val y = quotient n y.val (eval hy z)) :
    Function.Bijective g := by
  subst W
  have he : g = (globalChartIso hπ ho d hn).hom := by
    funext z
    obtain ⟨a,rfl⟩ := reduce_surj n d z
    apply Subtype.ext
    funext y
    exact (hg a y ((mem_principal_one ..).mp y.property)).trans
      (globalChartIso_eval hπ ho d hn a y).symm
  rw [he]
  exact ConcreteCategory.bijective_of_isIso _

theorem power_eval (t : Fin (k+1) → α) (y : pullOpenSet hπ ho (i.power_le k) (V hf t))
    (hy : (y.val.coord (productDen hf t)).isSome)
    (φ : chart f t →+* C (productDen hf t))
    (hφ : ∀ r, φ (algebraMap R (chart f t) r) = algebraMap R (C (productDen hf t)) r)
    (z : chart f t) :
    transitionAt hπ ho (i.power_le k) y.val (atPoint hf t ⟨_,y.property⟩ z) = eval hy (φ z) := by
  let x : V hf t := ⟨_,y.property⟩
  let g := (transitionAt hπ ho (i.power_le k) y.val).comp (atPoint hf t x)
  have hg (r : R) : g (algebraMap R (chart f t) r) = y.val.scalar r := by
    unfold g
    rw [RingHom.comp_apply,atPoint_base]
    exact transitionAt_scalar hπ ho (i.power_le k) y.val r
  obtain ⟨m,a,_,e⟩ := Ideal.exists_pow_mul_eq_algebraMap_affineBlowup (den_mem f t) z
  have h₁ := congrArg g e
  have h₂ := congrArg ((eval hy).comp φ) e
  rw [map_mul,map_pow,hg,hg] at h₁
  rw [map_mul,map_pow,RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply,
    hφ,hφ,eval_base,eval_base] at h₂
  exact ((active_regular hy).pow m).left (h₁.trans h₂.symm)

include hπ ho hn in
set_option maxHeartbeats 600000 in
theorem tuple_bijective (t : Fin (k+1) → α) : Function.Bijective (component hf t n) := by
  rcases i with ⟨I,hg,ha⟩
  change ideal f = I at hf
  subst I
  let i : Model π := ⟨ideal f,hg,ha⟩
  have e : ideal f = i.I := rfl
  let d := productDen e t
  let W := pullOpenSet hπ ho (i.power_le k) (V e t)
  let p := sectionTransition hπ ho n (i.power_le k) (V e t)
  let g : Fibre.Thick n d → sections n W := fun a ↦ p (component e t n a)
  have bg : Function.Bijective g := by
    apply chart_bijective hπ ho hn d W (power_open e hπ ho t)
    intro z y hy
    exact congrArg (quotient n y.val) (power_eval e hπ ho t y hy
      (RingHom.id _) (fun _ ↦ rfl) z)
  have bp : Function.Bijective p := power_sectionTransition hπ ho n k (V e t)
  constructor
  · intro a b he
    exact bg.1 (congrArg p he)
  intro w
  obtain ⟨z,hz⟩ := bg.2 (p w)
  exact ⟨z,bp.1 hz⟩

include hπ ho hn in
theorem bijective : ComponentsBijective hf n :=
  fun {_} t ↦ tuple_bijective hf hπ ho hn t

end ScottishThirtyNine.Charts.Center.Fibre.Tuple
end
