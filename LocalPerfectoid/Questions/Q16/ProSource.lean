module

public import LocalPerfectoid.Questions.Q16.Original

/-! # The original action as a morphism of pro-étale diamonds -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Etale

open TauCeti CategoryTheory Limits Site ScottishSixteen.Twisted ScottishSixteen.ProfiniteChart

variable {p : ℕ} [Fact p.Prime] {X : Aff p}

set_option maxHeartbeats 500000 in
theorem open_iff {Z : AdicSpace.{0}} (i j : X.space ⟶ Z)
    (hi : PreAdicSpace.IsOpenImmersion i.hom) (T : Aff p) (a b : T ⟶ X) :
    pMap p a ≫ (pSpace p).map i = pMap p b ≫ (pSpace p).map j ↔
    vMap p a ≫ (space p).map i = vMap p b ≫ (space p).map j := by
  let x := (Perf.forget p).map a ≫ i
  let y := (Perf.forget p).map b ≫ j
  have he : (pSpace p).map x = (pSpace p).map y ↔ (space p).map x = (space p).map y :=
    ⟨fun h ↦ change (f := (tests p).map x) (g := (tests p).map y) h,
      fun h ↦ congrArg (pSpace p).map (space_eq_in_open i a y h)⟩
  have hp₁ : (pSpace p).map x = pMap p a ≫ (pSpace p).map i := (pSpace p).map_comp _ _
  have hp₂ : (pSpace p).map y = pMap p b ≫ (pSpace p).map j := (pSpace p).map_comp _ _
  have hv₁ : (space p).map x = vMap p a ≫ (space p).map i := (space p).map_comp _ _
  have hv₂ : (space p).map y = vMap p b ≫ (space p).map j := (space p).map_comp _ _
  exact ⟨fun h ↦ hv₁.symm.trans ((he.mp (hp₁.trans (h.trans hp₂.symm))).trans hv₂),
    fun h ↦ hp₁.symm.trans ((he.mpr (hv₁.trans (h.trans hv₂.symm))).trans hp₂)⟩

variable (p) (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    (I : Sys)

theorem source_diamond : Diamond ((pSpace p).obj (actionSpace F p I)) := by
  let X := profinite p F Double
  let v (b : Bool) : pRep p X ⟶ (pSpace p).obj (actionSpace F p I) :=
    (pSpace p).map (sheet F p I b)
  refine ⟨Bool,fun _ ↦ X,v,pushout_effective (pro_action_pushout p F I),?_⟩
  have hs (b : Bool) : PreAdicSpace.IsOpenImmersion (sheet F p I b).hom := by
    unfold sheet; infer_instance
  intro l r
  apply Kernel.of_v (open_iff (X := X) _ (sheet F p I r) (hs l))
  apply ProRelation.diamond
  have h (b : Bool) := open_relation (X := profinite p F Double) (sheet F p I b) (sheet F p I b)
    (hs b) (𝟙 _) (𝟙 _) inferInstance inferInstance
    (IsKernelPair.id_of_mono (sheet F p I b)) (fun z ↦ ⟨profinite p F Double,𝟙 _,inferInstance,z,rfl⟩)
  have hj : PreAdicSpace.IsOpenImmersion (j F p I).hom := inferInstance
  have hk : PreAdicSpace.IsOpenImmersion (k F p I).hom := inferInstance
  cases l <;> cases r
  · exact h _
  · exact open_relation (X := X) _ _ (hs false) _ _ hj hk (OpenGlue.pb (j F p I) (k F p I))
      (open_charts p F (overlap F p I))
  · exact open_relation (X := X) _ _ (hs true) _ _ hk hj (OpenGlue.pb (j F p I) (k F p I)).flip
      (open_charts p F (overlap F p I))
  · exact h _

abbrev diamonds : ObjectProperty (Sheaf (proTopology p) (Type 1)) := Diamond

def source : (diamonds p).FullSubcategory :=
  ⟨(pSpace p).obj (actionSpace F p I),source_diamond p F I⟩

variable {I} in
def actionMap (σ : actionSpace F p I ⟶ actionSpace F p I) :
    source p F I ⟶ source p F I := ObjectProperty.homMk ((pSpace p).map σ)

end ScottishSixteen.Support.Perf.Etale
end
