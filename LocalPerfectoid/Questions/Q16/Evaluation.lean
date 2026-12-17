module
public import LocalPerfectoid.Questions.Q16.Coherent

/-! # A canonical candidate for the categorical quotient -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Orbit.Response
open CategoryTheory Opposite Site

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {G : Type} [Group G] {X : Sheaf J (Type 1)}
    (D : Sheaf J (Type 1) → Prop) (ρ : G →* End X)
    [∀ U : C, Small.{1} (Response D ρ U)]

def table : Cᵒᵖ ⥤ Type 1 where
  obj U := Shrink.{1} (Response D ρ U.unop)
  map f := TypeCat.ofHom fun a ↦ equivShrink.{1} _ (((equivShrink.{1} _).symm a).res f.unop)
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro a
    simp only [unop_id, res_id, Equiv.apply_symm_apply]
    rfl
  map_comp := by
    intro U V W f g
    apply ConcreteCategory.hom_ext
    intro a
    change equivShrink.{1} _ (((equivShrink.{1} _).symm a).res _) =
      equivShrink.{1} _ (((equivShrink.{1} _).symm (equivShrink.{1} _
        (((equivShrink.{1} _).symm a).res f.unop))).res g.unop)
    rw [unop_comp, res_comp, Equiv.symm_apply_apply]

abbrev pack (U : C) : Response D ρ U ≃ (table D ρ).obj (op U) := equivShrink.{1} _

theorem unpack_map {U V : C} (u : V ⟶ U) (a : (table D ρ).obj (op U)) :
    (pack D ρ V).symm ((table D ρ).map u.op a) = ((pack D ρ U).symm a).res u :=
  (pack D ρ V).symm_apply_apply _

theorem table_sheaf : Presheaf.IsSheaf J (table D ρ) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro U S hS x hx
  let a (V : C) (u : V ⟶ U) (hu : S u) := (pack D ρ V).symm (x u hu)
  have ha (V W : C) (u : V ⟶ U) (v : W ⟶ V) (hu : S u) :
      a W (v ≫ u) (S.downward_closed hu v) = (a V u hu).res v := by
    unfold a
    rw [hx.to_sieveCompatible u v hu, unpack_map]
  obtain ⟨t, ht⟩ := glue S hS a ha
  refine ⟨pack D ρ U t, ?_, ?_⟩
  · intro V u hu
    apply (pack D ρ V).symm.injective
    rw [unpack_map, Equiv.symm_apply_apply, ht _ _ hu]
  · intro y hy
    apply (pack D ρ U).symm.injective
    rw [Equiv.symm_apply_apply]
    apply sep S hS
    intro V u hu
    rw [← unpack_map, hy u hu, ht _ _ hu]

abbrev model : Sheaf J (Type 1) := ⟨table D ρ, table_sheaf D ρ⟩

/-- The map into the coherent families evaluates all invariant arrows. -/
def unit : X ⟶ model D ρ := ⟨{
  app := fun U ↦ TypeCat.ofHom fun x ↦ pack D ρ U.unop (taut x)
  naturality := by
    intro U V u
    apply ConcreteCategory.hom_ext
    intro x
    apply (pack D ρ V.unop).symm.injective
    change (pack D ρ V.unop).symm (pack D ρ V.unop (taut (X.obj.map u x))) =
      (pack D ρ V.unop).symm ((table D ρ).map u.unop.op (pack D ρ U.unop (taut x)))
    rw [Equiv.symm_apply_apply, unpack_map D ρ u.unop, Equiv.symm_apply_apply]
    ext f
    exact f.map.hom.naturality_apply u x }⟩

theorem unit_invariant (g : G) : (ρ g).asHom ≫ unit D ρ = unit D ρ := by
  ext U x
  apply congrArg (pack D ρ U.unop)
  ext f
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (fun m ↦ m.hom) (f.invariant g)) U) x

variable {D ρ}

def evaluate (f : Probe D ρ) : model D ρ ⟶ f.target := ⟨{
  app := fun U ↦ TypeCat.ofHom fun a ↦ ((pack D ρ U.unop).symm a).get f
  naturality := by
    intro U V u
    apply ConcreteCategory.hom_ext
    intro x
    change ((pack D ρ V.unop).symm ((table D ρ).map u.unop.op x)).get f = _
    rw [unpack_map D ρ u.unop]
    rfl }⟩

theorem unit_evaluate (f : Probe D ρ) : unit D ρ ≫ evaluate f = f.map := by
  ext U x
  change ((pack D ρ U.unop).symm (pack D ρ U.unop (taut x))).get f = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem evaluate_ext {Y : Sheaf J (Type 1)} (f g : Y ⟶ model D ρ)
    (h : ∀ t, f ≫ evaluate t = g ≫ evaluate t) : f = g := by
  ext U x
  apply (pack D ρ U.unop).symm.injective
  ext t
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun m ↦ m.hom) (h t)) U) x

/-- If the canonical sheaf is in the class of targets, the invariant
mapping property follows from coherence alone. -/
theorem universal (h : D (model D ρ)) : HasQuotient D ρ := by
  let q : Probe D ρ := ⟨model D ρ, h, unit D ρ, unit_invariant D ρ⟩
  have he (f : Probe D ρ) (g : model D ρ ⟶ f.target) (hg : unit D ρ ≫ g = f.map) :
      evaluate q ≫ g = evaluate f := by
    ext U x
    exact ((pack D ρ U.unop).symm x).coh q f g hg
  have hi : evaluate q = 𝟙 (model D ρ) := by
    apply evaluate_ext
    intro t
    rw [Category.id_comp]
    exact he t _ (unit_evaluate t)
  refine ⟨q, fun f ↦ ⟨evaluate f, unit_evaluate f, ?_⟩⟩
  intro g hg
  have e := he f g hg
  rwa [hi, Category.id_comp] at e

end ScottishSixteen.Support.Orbit.Response
end
