module
public import LocalPerfectoid.Questions.Q16.Coherent

/-! # The least invariant kernel and its canonical sheaf quotient -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Orbit.Least
open CategoryTheory Opposite Site

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {G : Type} [Group G] {X : Sheaf J (Type 1)}
    (D : Sheaf J (Type 1) → Prop) (ρ : G →* End X)

/-- The intersection of invariant kernels. This is a small relation,
even if the target class lives in a larger universe. -/
def rel (Z : Cᵒᵖ) : Setoid (X.obj.obj Z) where
  r x y := ∀ f : Probe D ρ, f.map.hom.app Z x = f.map.hom.app Z y
  iseqv := {
    refl := fun _ _ ↦ rfl
    symm := fun h f ↦ (h f).symm
    trans := fun h k f ↦ (h f).trans (k f) }

lemma stable {Y Z : Cᵒᵖ} (u : Y ⟶ Z) {x y : X.obj.obj Y}
    (h : (rel D ρ Y).r x y) : (rel D ρ Z).r (X.obj.map u x) (X.obj.map u y) := by
  intro f
  rw [f.map.hom.naturality_apply, f.map.hom.naturality_apply, h f]

def pre : Cᵒᵖ ⥤ Type 1 where
  obj Z := Quotient (rel D ρ Z)
  map u := TypeCat.ofHom (Quotient.map (X.obj.map u) (fun _ _ ↦ stable D ρ u))
  map_id Z := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact congrArg (Quotient.mk (rel D ρ Z))
               (ConcreteCategory.congr_hom (X.obj.map_id Z) x)
  map_comp := by
    intro Z Y T u v
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact congrArg (Quotient.mk (rel D ρ T))
               (ConcreteCategory.congr_hom (X.obj.map_comp u v) x)

def proj : X.obj ⟶ pre D ρ where
  app Z := TypeCat.ofHom (Quotient.mk (rel D ρ Z))
  naturality _ _ _ := rfl

abbrev space := (sheaf J).obj (pre D ρ)
def π : X ⟶ space D ρ := ⟨proj D ρ ≫ toSheafify J (pre D ρ)⟩

instance : Presheaf.IsLocallySurjective J (proj D ρ) :=
  Presheaf.isLocallySurjective_of_surjective J _ fun _ ↦ Quotient.mk_surjective

instance : Epi (π D ρ) := by
  rw [← Sheaf.isLocallySurjective_iff_epi]
  change Presheaf.IsLocallySurjective J (proj D ρ ≫ toSheafify J (pre D ρ))
  infer_instance

theorem invariant (g : G) : (ρ g).asHom ≫ π D ρ = π D ρ := by
  ext Z x
  apply congrArg ((toSheafify J (pre D ρ)).app Z)
  apply Quotient.sound (s := rel D ρ Z)
  intro f
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun m ↦ m.hom) (f.invariant g)) Z) x

variable {D ρ}

def down (f : Probe D ρ) : pre D ρ ⟶ f.target.obj where
  app Z := TypeCat.ofHom (Quotient.lift (f.map.hom.app Z) (fun _ _ h ↦ h f))
  naturality Z T u := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact f.map.hom.naturality_apply u x

def evaluate (f : Probe D ρ) : space D ρ ⟶ f.target :=
  ⟨sheafifyLift J (down f) f.target.property⟩

theorem fac (f : Probe D ρ) : π D ρ ≫ evaluate f = f.map := by
  apply (sheafToPresheaf J (Type 1)).map_injective
  change (proj D ρ ≫ toSheafify J (pre D ρ)) ≫ sheafifyLift J (down f) f.target.property = f.map.hom
  rw [Category.assoc, toSheafify_sheafifyLift]
  rfl

theorem eq_iff (D : Sheaf J (Type 1) → Prop) (ρ : G →* End X)
    (Z : Cᵒᵖ) (x y : X.obj.obj Z) :
    (π D ρ).hom.app Z x = (π D ρ).hom.app Z y ↔ (rel D ρ Z).r x y := by
  constructor
  · intro h f
    rw [← fac f]
    exact congrArg ((evaluate f).hom.app Z) h
  · intro h
    exact congrArg ((toSheafify J (pre D ρ)).app Z) (Quotient.sound (s := rel D ρ Z) h)

/-- Containment of the kernel in every invariant kernel is equivalent
to realizing the intersection. -/
def Minimal (q : Probe D ρ) : Prop :=
  ∀ (Z : Cᵒᵖ) (x y : X.obj.obj Z), q.map.hom.app Z x = q.map.hom.app Z y → (rel D ρ Z).r x y

theorem Minimal.injective {q : Probe D ρ} (h : Minimal q) :
    Sheaf.IsLocallyInjective (evaluate q) := by
  change Presheaf.IsLocallyInjective J (sheafifyLift J (down q) q.target.property)
  rw [← Presheaf.comp_isLocallyInjective_iff J (toSheafify J (pre D ρ)),
    toSheafify_sheafifyLift]
  apply Presheaf.isLocallyInjective_of_injective
  intro Z x y
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y => exact fun e ↦ Quotient.sound (s := rel D ρ Z) (h Z x y e)

theorem Minimal.mono {q : Probe D ρ} (h : Minimal q) : Mono (evaluate q) := by
  have := h.injective
  exact Sheaf.mono_of_isLocallyInjective _

theorem iso_of_minimal (q : Probe D ρ) [Epi q.map] (h : Minimal q) :
    IsIso (evaluate q) :=
  (Sheaf.isLocallyBijective_iff_isIso _).mp ⟨h.injective,
    (Sheaf.isLocallySurjective_iff_epi _).mpr (epi_of_epi_fac (fac q))⟩

theorem necessary (q : Probe D ρ)
    (h : ∀ f : Probe D ρ, ∃! g : q.target ⟶ f.target, q.map ≫ g = f.map) :
    Minimal q := by
  intro Z x y e f
  obtain ⟨g, hg, _⟩ := h f
  rw [← hg]
  exact congrArg (g.hom.app Z) e

/-- The least-kernel test for a particular epimorphic invariant map. -/
theorem minimal_iff (q : Probe D ρ) [Epi q.map] :
    Minimal q ↔ ∀ f : Probe D ρ, ∃! g : q.target ⟶ f.target, q.map ≫ g = f.map := by
  constructor
  · intro h f
    have := iso_of_minimal q h
    let g := inv (evaluate q) ≫ evaluate f
    have hg : q.map ≫ g = f.map := by
      unfold g
      rw [← fac q, Category.assoc, IsIso.hom_inv_id_assoc, fac]
    exact ⟨g, hg, fun _ h' ↦ (cancel_epi q.map).mp (h'.trans hg.symm)⟩
  · exact necessary q

/-- The intersection itself is enough whenever its quotient sheaf
belongs to the class of targets. -/
theorem quotient (h : D (space D ρ)) : HasQuotient D ρ :=
  ⟨⟨space D ρ, h, π D ρ, invariant D ρ⟩, fun f ↦ ⟨evaluate f, fac f, fun _ hg ↦
    (cancel_epi (π D ρ)).mp (hg.trans (fac f).symm)⟩⟩

end ScottishSixteen.Support.Orbit.Least
end
