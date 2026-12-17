module
public import LocalPerfectoid.Questions.Q16.SiteGluing

/-! # Orbit sheaves on a site -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Orbit

open CategoryTheory Opposite Site

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {G : Type} [Group G] {X : Sheaf J (Type 1)} (ρ : G →* End X)

def rel (Z : Cᵒᵖ) : Setoid (X.obj.obj Z) where
  r x y := ∃ g, (ρ g).asHom.hom.app Z x = y
  iseqv := {
    refl := fun x ↦ ⟨1, by rw [map_one]; rfl⟩
    symm := by
      rintro x _ ⟨g, rfl⟩
      refine ⟨g⁻¹, ?_⟩
      change (ρ g⁻¹ * ρ g).asHom.hom.app Z x = x
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    trans := by
      rintro x _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h * g, by rw [map_mul]; rfl⟩ }

lemma stable {Y Z : Cᵒᵖ} (f : Y ⟶ Z) {x y : X.obj.obj Y}
    (h : (rel ρ Y).r x y) : (rel ρ Z).r (X.obj.map f x) (X.obj.map f y) := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g, (ρ g).asHom.hom.naturality_apply f x⟩

/-- The sectionwise orbit presheaf. -/
def pre : Cᵒᵖ ⥤ Type 1 where
  obj Z := Quotient (rel ρ Z)
  map f := TypeCat.ofHom (Quotient.map (X.obj.map f) (fun _ _ ↦ stable ρ f))
  map_id Z := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact congrArg (Quotient.mk (rel ρ Z)) (ConcreteCategory.congr_hom (X.obj.map_id Z) x)
  map_comp := by
    intro Z Y T f g
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact congrArg (Quotient.mk (rel ρ T))
               (ConcreteCategory.congr_hom (X.obj.map_comp f g) x)

def proj : X.obj ⟶ pre ρ where
  app Z := TypeCat.ofHom (Quotient.mk (rel ρ Z))
  naturality _ _ _ := rfl

abbrev space := (sheaf J).obj (pre ρ)

def π : X ⟶ space ρ := ⟨proj ρ ≫ toSheafify J (pre ρ)⟩

theorem invariant (g : G) : (ρ g).asHom ≫ π ρ = π ρ := by
  ext Z x
  exact congrArg ((toSheafify J (pre ρ)).app Z)
    (Quotient.sound (s := rel ρ Z) (show (rel ρ Z).r x ((ρ g).asHom.hom.app Z x) from
      ⟨g, rfl⟩)).symm

variable {Y : Sheaf J (Type 1)} (m : X ⟶ Y) (hm : ∀ g, (ρ g).asHom ≫ m = m)

def down (hm : ∀ g, (ρ g).asHom ≫ m = m) : pre ρ ⟶ Y.obj where
  app Z := TypeCat.ofHom (Quotient.lift (m.hom.app Z) (by
    rintro x y ⟨g, rfl⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun f : X ⟶ Y ↦ f.hom) (hm g)) Z) x).symm))
  naturality Z T f := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact m.hom.naturality_apply f x

instance : Presheaf.IsLocallySurjective J (proj ρ) := by
  exact Presheaf.isLocallySurjective_of_surjective J _ fun _ ↦ Quotient.mk_surjective

instance : Epi (π ρ) := by
  rw [← Sheaf.isLocallySurjective_iff_epi]
  change Presheaf.IsLocallySurjective J (proj ρ ≫ toSheafify J (pre ρ))
  infer_instance

include hm in
/-- The orbit space has the invariant universal property in sheaves. -/
theorem desc : ∃! d : space ρ ⟶ Y, π ρ ≫ d = m := by
  let d : space ρ ⟶ Y := ⟨sheafifyLift J (down ρ m hm) Y.property⟩
  have hd : π ρ ≫ d = m := by
    apply (sheafToPresheaf J (Type 1)).map_injective
    change (proj ρ ≫ toSheafify J (pre ρ)) ≫ sheafifyLift J (down ρ m hm) Y.property = m.hom
    rw [Category.assoc, toSheafify_sheafifyLift]
    rfl
  exact ⟨d, hd, fun _ h ↦ (cancel_epi (π ρ)).mp (h.trans hd.symm)⟩

/-- On an affinoid test this is the sieve of maps on which one actual
group element translates the first restriction to the second. -/
def translates {U : C} (x y : X.obj.obj (op U)) : Sieve U where
  arrows V f := (rel ρ (op V)).r (X.obj.map f.op x) (X.obj.map f.op y)
  downward_closed := by
    intro V W f hf g
    rw [op_comp, X.obj.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    exact stable ρ g.op hf

theorem eq_iff {U : C} (x y : X.obj.obj (op U)) :
    (π ρ).hom.app (op U) x = (π ρ).hom.app (op U) y ↔ translates ρ x y ∈ J U := by
  constructor
  · intro h
    refine J.superset_covering ?_ (Presheaf.equalizerSieve_mem J
      (toSheafify J (pre ρ)) (X := op U) ((proj ρ).app _ x) ((proj ρ).app _ y) h)
    intro V f hf
    exact Quotient.exact (s := rel ρ (op V)) hf
  · intro h
    apply (((space ρ).property.isSheafFor _ h).isSeparatedFor.ext)
    intro V f hf
    rw [← (π ρ).hom.naturality_apply, ← (π ρ).hom.naturality_apply]
    exact congrArg ((toSheafify J (pre ρ)).app (op V))
      (Quotient.sound (s := rel ρ (op V)) hf)

end ScottishSixteen.Support.Orbit
end
