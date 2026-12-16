module
public import LocalPerfectoid.Questions.Q20.BoundaryDescent
public import LocalPerfectoid.Questions.Q20.GluedAction
public import LocalPerfectoid.Questions.Q20.SectionMaps
public import LocalPerfectoid.Questions.Q20.GluedPerfectoid

/-! # Constructing the equivariant map to the boundary quotient -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000


open Filter

variable {p : ℕ} [Fact p.Prime] {A B W : Type} [NormedCommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] [NormedCommRing W]
    {H J : ℕ → Type} [∀ i, NormedCommRing (H i)] [∀ i, NormedCommRing (J i)]
    [∀ i, IsUltrametricDist (H i)] [∀ i, IsUltrametricDist (J i)]
    (h : ∀ i, ‖(1:H i)‖ ≤ 1) (k : ∀ i, ‖(1:J i)‖ ≤ 1)
    [CompleteSpace (Corona H h)] [CompleteSpace (Corona J k)]
    [IsTateRing (Corona H h)] [IsTateRing (Corona J k)]
    [IsPerfectoidTateRing p (Corona H h)] [IsPerfectoidTateRing p (Corona J k)]
    (hn : ∀ i, IsPowMul (‖·‖ : H i → ℝ)) (f : ∀ i, B →+* H i)
    (hf : ∀ i a, ‖f i (algebraMap A B a)‖ ≤ ‖a‖)
    (l : ∀ i, H i →+* J i) (r : ∀ i, H (i+1) →+* J i)
    (hl : ∀ i x, ‖l i x‖ ≤ ‖x‖) (hr : ∀ i x, ‖r i x‖ ≤ ‖x‖)
    (hm : ∀ i y, l i (f i y) = r i (f (i+1) y))
    (G : Type) [Group G] [MulSemiringAction G B] [MulSemiringAction G W]
    [∀ i, MulSemiringAction G (H i)]
    (he : ∀ (g : G) i (x : H i), ‖g • x‖ ≤ ‖x‖)
    (hw : ∀ (g : G) (x : W), ‖g • x‖ ≤ ‖x‖)
    (hfg : ∀ i (g : G) x, f i (g • x) = g • f i x)

include hm hw hfg in
theorem to_boundary (d : A) (hd : Tendsto (fun i ↦ ‖f i (algebraMap A B d)‖) atTop (𝓝 0))
    (b : B →+* W) (hbg : ∀ (g : G) x, b (g • x) = g • b x)
    (hb : BoundaryExtends p d b) :
    ∃ θ : W →+* Corona H h, Continuous θ ∧
      (∀ x, Corona.red (Box.sections h hn f hf x) = θ (b x)) ∧
      (∀ (g : G) x, θ (g • x) = Corona.act G he h g (θ x)) ∧
      (∀ x, Corona.map h k id tendsto_id l hl (θ x) =
        Corona.map h k (fun i ↦ i+1) (tendsto_add_atTop_nat 1) r hr (θ x)) := by
  have hcont := Corona.sections_continuous h hn f hf
  have hkill := Corona.sections_kill h hn f hf d hd
  obtain ⟨θ,⟨hθ,hθ'⟩,_⟩ := hb _ _ hcont hkill
  refine ⟨θ,hθ,fun x ↦ (hθ' x).symm,?_,?_⟩
  · intro g x
    let u := MulSemiringAction.toRingHom G W g
    have hu : Continuous u := contract_continuous u (hw g)
    have hv : Continuous (Corona.act G he h g) :=
      Corona.map_continuous h h id tendsto_id (fun i ↦ MulSemiringAction.toRingHom G (H i) g) (he g)
    refine DFunLike.congr_fun (hb.commutes hcont hkill hθ hθ' u _ hu hv ?_) x
    intro y
    change θ (g • b y) = _
    rw [←hbg,hθ']
    apply congrArg (Corona.red (E := H) (h := h))
    apply Box.ext
    intro i
    exact hfg i g y
  · intro x
    have hl' := Corona.map_continuous h k id tendsto_id l hl
    have hr' := Corona.map_continuous h k (fun i ↦ i+1) (tendsto_add_atTop_nat 1) r hr
    exact DFunLike.congr_fun (hb.agree hcont hkill hθ hθ' _ _ hl' hr'
      (Corona.sections_agree h hn f hf k id (fun i ↦ i+1) tendsto_id
        (tendsto_add_atTop_nat 1) l r hl hr hm)) x

end ScottishTwenty.Shell
end
