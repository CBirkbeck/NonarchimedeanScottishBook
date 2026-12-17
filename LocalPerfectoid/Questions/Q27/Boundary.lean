module

public import LocalPerfectoid.Questions.Q39.MayerVietoris

/-!
# A two-open obstruction in first sheaf cohomology

The section on the intersection gives a class in ordinary derived
cohomology, with a precise splitting criterion for the image under a
coefficient endomorphism. No acyclicity of the opens is required.
-/

@[expose] public section
noncomputable section

namespace ScottishTwentySeven

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
  TauCeti.CategoryTheory ScottishThirtyNine.Mayer

universe u
variable {X : Type u} [TopologicalSpace X]
  (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
  (U V : Opens X) (hu : U ⊔ V = ⊤)

def coverTerminal (h : U ⊔ V = ⊤) : IsTerminal (U ⊔ V) := by
  rw [h]
  exact isTerminalTop

/-- The connecting homomorphism for the two-open cover. -/
def connecting : F.obj.obj (op (U ⊓ V)) →+ F.H 1 :=
  let e := Sheaf.cohomologyPresheafEvaluationIsoFunctorH (Opens.grothendieckTopology X)
    1 (coverTerminal U V hu)
  (e.hom.app F).hom.comp ((boundary F 0 U V).comp
    (cohomologyZeroSectionsEquiv F (U ⊓ V)).symm.toAddMonoidHom)

/-- The class of a section dies after applying `s` exactly when the
resulting section splits over the cover. -/
theorem connecting_iff (s : F ⟶ F) (z : F.obj.obj (op (U ⊓ V))) :
    Sheaf.H.map s 1 (connecting F U V hu z) = 0 ↔
      ∃ (a : F.obj.obj (op U)) (b : F.obj.obj (op V)),
        s.hom.app (op (U ⊓ V)) z =
          F.obj.map (homOfLE inf_le_left).op a - F.obj.map (homOfLE inf_le_right).op b := by
  let e := Sheaf.cohomologyPresheafEvaluationIsoFunctorH (Opens.grothendieckTopology X)
    1 (coverTerminal U V hu)
  let g : F.H' 1 (U ⊔ V) →+ F.H 1 := (e.hom.app F).hom
  have hg : Function.Injective g := (ConcreteCategory.bijective_of_isIso (e.hom.app F)).1
  let t := (cohomologyZeroSectionsEquiv F (U ⊓ V)).symm z
  have h : Sheaf.H.map s 1 (connecting F U V hu z) =
      g (boundary F 0 U V (act s 0 (U ⊓ V) t)) := by
    have eq : act s 1 (U ⊔ V) (boundary F 0 U V t) =
        boundary F 0 U V (act s 0 (U ⊓ V) t) := act_boundary s 0 1 U V t
    rw [← eq]
    exact ConcreteCategory.congr_hom (e.hom.naturality s).symm _
  have ht : cohomologyZeroSectionsEquiv F (U ⊓ V) (act s 0 (U ⊓ V) t) =
      s.hom.app (op (U ⊓ V)) z := by
    rw [show _ = _ from cohomologyZeroSectionsEquiv_naturality_right s (U ⊓ V) t]
    exact congrArg _ (AddEquiv.apply_symm_apply _ _)
  rw [h, map_eq_zero_iff _ hg, boundary_eq_zero_iff, ← ht]
  constructor
  · rintro ⟨a, b, he⟩
    refine ⟨cohomologyZeroSectionsEquiv F U a, cohomologyZeroSectionsEquiv F V b, ?_⟩
    rw [← he, map_sub]
    exact congrArg₂ (· - ·)
      (cohomologyZeroSectionsEquiv_naturality_left F (homOfLE inf_le_left) a)
      (cohomologyZeroSectionsEquiv_naturality_left F (homOfLE inf_le_right) b)
  · rintro ⟨a, b, he⟩
    obtain ⟨a, rfl⟩ := (cohomologyZeroSectionsEquiv F U).surjective a
    obtain ⟨b, rfl⟩ := (cohomologyZeroSectionsEquiv F V).surjective b
    refine ⟨a, b, (cohomologyZeroSectionsEquiv F (U ⊓ V)).injective ?_⟩
    rw [map_sub, he]
    exact congrArg₂ (· - ·)
      (cohomologyZeroSectionsEquiv_naturality_left F (homOfLE inf_le_left) a)
      (cohomologyZeroSectionsEquiv_naturality_left F (homOfLE inf_le_right) b)

end ScottishTwentySeven
end
