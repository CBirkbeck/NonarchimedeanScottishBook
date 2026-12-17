module
public import LocalPerfectoid.Questions.Q20.BoundaryProduct
public import LocalPerfectoid.Questions.Q20.ShellRoots

/-! # Restriction maps and Frobenius on the boundary -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology

section Scale
variable {Z Y : Type} [NormedCommRing Z] [NormedCommRing Y] {c : ℝ}
    (u : Scale Z c) (hc : c < 1)
    (hz : IsPowMul (‖·‖ : Z → ℝ))

include hc in
theorem Scale.pseudo : IsPseudoUniformizer (u.u : Z) :=
  IsPseudoUniformizer.of_norm_lt_one u.u.isUnit (u.small.trans_lt hc)

variable [CompleteSpace Z] [IsTateRing Z] {p : ℕ} [Fact p.Prime]
    [IsPerfectoidTateRing p Z]

include u hc hz in
/-- A chosen approximate root has the same precision, measured by p,
after passing to any continuous target with a power-multiplicative norm. -/
theorem Scale.root_image (x : Z) (hx : ‖x‖ ≤ 1) :
    ∃ y : Z, ‖y ^ p - x‖ ≤ ‖(p : Z)‖ ∧
      ∀ (Y : Type) [NormedCommRing Y] (_v : Scale Y c), IsPowMul (‖·‖ : Y → ℝ) →
        ∀ (θ : Z →+* Y), Continuous θ → ‖θ (y ^ p - x)‖ ≤ ‖(p : Y)‖ := by
  let a : powerBoundedSubring Z :=
    ⟨x, mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one hx)⟩
  obtain ⟨y, d, he⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) a
  have hh : x - y.val ^ p = (p : Z) * d.val := congrArg Subtype.val he
  have hb := mem_powerBoundedSubring.mp d.property
  refine ⟨y.val, ?_, ?_⟩
  · rw [norm_sub_rev, hh]
    exact unit_mul (((u.pseudo hc).isPowerBounded_iff_norm_le_one hz).mp hb)
  · intro Y _ v hy θ hθ
    have he' := IsPowerBounded.map_of_isPseudoUniformizer (u.pseudo hc) hθ.continuousAt hb
    rw [map_sub, norm_sub_rev, ← map_sub, hh, map_mul, map_natCast]
    exact unit_mul (((v.pseudo hc).isPowerBounded_iff_norm_le_one hy).mp he')

end Scale

theorem contract_continuous {X Y : Type} [NormedCommRing X] [NormedCommRing Y]
    (f : X →+* Y) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) : Continuous f :=
  (LipschitzWith.mk_one fun (x y : X) ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact hf _).continuous

variable {E F : ℕ → Type} [∀ i, NormedCommRing (E i)] [∀ i, NormedCommRing (F i)]
  (h : ∀ i, ‖(1 : E i)‖ ≤ 1) (k : ∀ i, ‖(1 : F i)‖ ≤ 1)
  (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop)
  (f : ∀ i, E (σ i) →+* F i) (hf : ∀ i x, ‖f i x‖ ≤ ‖x‖)

def Box.map : Box E h →+* Box F k where
  toFun x := Box.ofFn k (fun i ↦ f i (Box.eval (σ i) x))
    (fun i ↦ (hf i _).trans (Box.eval_le x _))
  map_zero' := by apply Box.ext; intro i; rw [eval_ofFn, map_zero, map_zero, map_zero]
  map_one' := by apply Box.ext; intro i; rw [eval_ofFn, map_one, map_one, map_one]
  map_add' := by
    intro x y
    apply Box.ext
    intro i
    rw [eval_ofFn, map_add, map_add, map_add, eval_ofFn, eval_ofFn]
  map_mul' := by
    intro x y
    apply Box.ext
    intro i
    rw [eval_ofFn, map_mul, map_mul, map_mul, eval_ofFn, eval_ofFn]

theorem Box.eval_map (x : Box E h) (i : ℕ) :
    Box.eval i (Box.map h k σ f hf x) = f i (Box.eval (σ i) x) := rfl

/-- A cofinal reindexing followed by contractive maps induces a map
of the boundary quotients. -/
def Corona.map : Corona E h →+* Corona F k :=
  Ideal.Quotient.lift _ (red.comp (Box.map h k σ f hf)) (by
    intro x hx
    apply red_zero.mpr
    change Tendsto (fun i ↦ ‖Box.eval i x‖) atTop (𝓝 0) at hx
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ hf i _)
      (hx.comp hσ))

theorem Corona.map_red (x : Box E h) :
    Corona.map h k σ hσ f hf (Corona.red x) = Corona.red (Box.map h k σ f hf x) := rfl

variable [∀ i, IsUltrametricDist (E i)] [∀ i, IsUltrametricDist (F i)]

theorem Corona.map_le (x : Corona E h) : ‖Corona.map h k σ hσ f hf x‖ ≤ ‖x‖ := by
  obtain ⟨x, rfl⟩ := red_surj x
  rw [map_red, norm_le_iff]
  intro t ht
  filter_upwards [hσ.eventually (eventually_lt ht)] with i hi
  exact (hf i _).trans hi.le

theorem Corona.map_continuous : Continuous (Corona.map h k σ hσ f hf) :=
  contract_continuous _ (map_le h k σ hσ f hf)

theorem Corona.red_continuous : Continuous (Corona.red (E := E) (h := h)) :=
  contract_continuous _ (Ideal.Quotient.norm_mk_le _)

end ScottishTwenty.Shell
end
