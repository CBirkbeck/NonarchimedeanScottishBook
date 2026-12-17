module

public import LocalPerfectoid.Questions.Q16.Diamonds
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-! # The atlas relation is also a pullback after v-sheafification

This proof uses left exactness of sheafification. There is no assumption
of subcanonicity.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti CategoryTheory Limits Site Set Opposite

variable {p : ℕ} [Fact p.Prime] {A B X : Aff p} {Y : Sheaf (vTopology p) (Type 1)}

abbrev chartMap (v : vRep p A ⟶ Y) : rep A ⟶ Y.obj :=
  (sheafificationAdjunction (vTopology p) (Type 1)).homEquiv (rep A) Y v

theorem chartMap_app (v : vRep p A ⟶ Y) (a : X ⟶ A) :
    (chartMap v).app (op X) ⟨a⟩ = value (vMap p a ≫ v) := by
  rw [value_comp]
  have e := (uliftYonedaEquiv_naturality (chartMap v) a.op).symm
  change (chartMap v).app (op X) ⟨𝟙 _ ≫ a⟩ = _ at e
  rwa [Category.id_comp] at e

theorem chartMap_desc (v : vRep p A ⟶ Y) :
    (sheaf (vTopology p)).map (chartMap v) ≫
      (sheafificationAdjunction (vTopology p) (Type 1)).counit.app Y = v := by
  let adj := sheafificationAdjunction (vTopology p) (Type 1)
  exact (adj.homEquiv (rep A) Y).symm_apply_apply v

theorem DiamondRelation.pullback {v : vRep p A ⟶ Y} {w : vRep p B ⟶ Y}
    (h : DiamondRelation v w) :
    ∃ (R : AdicSpace.{0}) (s : R ⟶ A.space) (t : R ⟶ B.space),
      ProEtale (B := A) s ∧ ProEtale (B := B) t ∧
      IsPullback ((space p).map s) ((space p).map t) v w := by
  obtain ⟨R, s, t, hs, ht, sound, lift⟩ := h
  refine ⟨R, s, t, hs, ht, ?_⟩
  let f : (tests p).obj R ⟶ rep A := (tests p).map s
  let g : (tests p).obj R ⟶ rep B := (tests p).map t
  have hfg (X : Aff p) (u : X.space ⟶ R) :
      (chartMap v).app (op X) (f.app (op X) ⟨u⟩) = (chartMap w).app (op X) (g.app (op X) ⟨u⟩) :=
    (chartMap_app v (X := X) (show X.space ⟶ A.space from u ≫ s)).trans
      ((congrArg value (sound X u)).trans
        (chartMap_app w (X := X) (show X.space ⟶ B.space from u ≫ t)).symm)
  have pb : IsPullback f g (chartMap v) (chartMap w) := by
    refine IsPullback.of_forall_isPullback_app fun Z ↦ ?_
    let X := Z.unop
    rw [Types.isPullback_iff]
    refine ⟨ConcreteCategory.hom_ext _ _ (fun u ↦ hfg X u.down), ?_, ?_⟩
    · rintro ⟨u⟩ ⟨k⟩ ⟨h₁, h₂⟩
      let a : X ⟶ A := show X.space ⟶ A.space from k ≫ s
      let b : X ⟶ B := show X.space ⟶ B.space from k ≫ t
      have he : vMap p a ≫ v = vMap p b ≫ w := sound X k
      exact ULift.ext ((lift X a b he).unique
        ⟨congrArg ULift.down h₁, congrArg ULift.down h₂⟩ ⟨rfl, rfl⟩)
    · rintro ⟨a⟩ ⟨b⟩ e
      have he := (chartMap_app v (X := X) a).symm.trans (e.trans (chartMap_app w (X := X) b))
      obtain ⟨u, ⟨hu, hv⟩, _⟩ := lift X a b (value.injective he)
      exact ⟨⟨u⟩, ULift.ext hu, ULift.ext hv⟩
  let ε := (sheafificationAdjunction (vTopology p) (Type 1)).counit.app Y
  refine (pb.map (sheaf (vTopology p))).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (asIso ε) ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (chartMap_desc v).trans (Category.id_comp _).symm
  · exact (chartMap_desc w).trans (Category.id_comp _).symm

end ScottishSixteen.Support.Perf
end
