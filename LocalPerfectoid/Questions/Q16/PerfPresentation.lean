module
public import LocalPerfectoid.Questions.Q16.PerfQuotient
public import LocalPerfectoid.Questions.Q16.PerfCovers

/-! # The sheafified quotient of the represented atlas relation -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Space
open CategoryTheory Opposite Site

namespace Atlas

variable {p : ℕ} [Fact p.Prime] {J : GrothendieckTopology (Aff p)}
    (Y : Sheaf (topology J) (Type 1)) {ι : Type}
    (U : ι → Aff p) (v : ∀ i, Sections Y (U i))

/-- The pointwise coproduct of the representable presheaves. -/
abbrev Raw (T : (Space p)ᵒᵖ) := ULift.{1} (Σ i, T.unop ⟶ (affine p).obj (U i))

def eval (T : (Space p)ᵒᵖ) (x : Raw U T) : Y.obj.obj T :=
  Y.obj.map x.down.2.op (v x.down.1)

def res {T W : (Space p)ᵒᵖ} (k : T ⟶ W) (x : Raw U T) : Raw U W :=
  ⟨x.down.1, k.unop ≫ x.down.2⟩

theorem eval_res {T W : (Space p)ᵒᵖ} (k : T ⟶ W) (x : Raw U T) :
    eval Y U v W (res U k x) = Y.obj.map k (eval Y U v T x) := by
  simp only [res, eval, op_comp, Functor.map_comp, Quiver.Hom.op_unop]; rfl

abbrev rel (T : (Space p)ᵒᵖ) := Setoid.ker (eval Y U v T)

/-- The sectionwise quotient by the kernel equivalence relation.
For a diamond atlas each pair of summands has a representing space
with two pro-étale projections by the condition 'AtlasPair'. -/
def rawQuotient : (Space p)ᵒᵖ ⥤ Type 1 where
  obj T := Quotient (rel Y U v T)
  map k := TypeCat.ofHom (Quotient.map (res U k) (by
    intro x y h
    change eval Y U v _ (res U k x) = eval Y U v _ (res U k y)
    rw [eval_res, eval_res, show eval Y U v _ x = eval Y U v _ y from h]))
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      exact Quotient.sound (s := rel Y U v T) (show eval Y U v T (res U (𝟙 T) x) = eval Y U v T x
        by rw [eval_res, Y.obj.map_id]; rfl)
  map_comp k l := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      exact Quotient.sound (s := rel Y U v _) (show eval Y U v _ (res U (k ≫ l) x) =
        eval Y U v _ (res U l (res U k x)) by
        rw [eval_res, eval_res, eval_res, Functor.map_comp]; rfl)

def toTarget : rawQuotient Y U v ⟶ Y.obj where
  app T := TypeCat.ofHom (Quotient.lift (eval Y U v T) (fun _ _ h ↦ h))
  naturality T W k := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact eval_res Y U v k x

theorem injective (T : (Space p)ᵒᵖ) : Function.Injective ((toTarget Y U v).app T) := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y => exact fun h ↦ Quotient.sound (s := rel Y U v T) h

def comparison : (sheaf (topology J)).obj (rawQuotient Y U v) ⟶ Y :=
  ⟨sheafifyLift _ (toTarget Y U v) Y.property⟩

theorem iso_iff : IsIso (comparison Y U v) ↔ Covers Y U v := by
  rw [← Sheaf.isLocallyBijective_iff_isIso (comparison Y U v)]
  change (Presheaf.IsLocallyInjective _ (sheafifyLift _ (toTarget Y U v) Y.property) ∧
    Presheaf.IsLocallySurjective _ (sheafifyLift _ (toTarget Y U v) Y.property)) ↔ _
  rw [← Presheaf.comp_isLocallyInjective_iff _ (toSheafify (topology J) (rawQuotient Y U v)),
    ← Presheaf.comp_isLocallySurjective_iff _ (toSheafify (topology J) (rawQuotient Y U v)),
    toSheafify_sheafifyLift, and_iff_right
      (Presheaf.isLocallyInjective_of_injective _ _ (injective Y U v))]
  constructor
  · intro h T z
    refine ⟨_, Presheaf.imageSieve_mem _ (toTarget Y U v) z, ?_⟩
    rintro Z k ⟨x, hx⟩
    induction x using Quotient.inductionOn with
    | _ x => exact ⟨x.down.1, x.down.2, hx.symm⟩
  · intro h
    constructor
    intro T z
    obtain ⟨S, hS, H⟩ := h T z
    refine (topology J).superset_covering ?_ hS
    intro Z k hk
    obtain ⟨i, a, ha⟩ := H Z k hk
    exact ⟨Quotient.mk (rel Y U v (op Z)) ⟨i, a⟩, ha.symm⟩

end Atlas

variable {p : ℕ} [Fact p.Prime] {J : GrothendieckTopology (Aff p)}

/-- Effective relation presentation on the full site, with the
actual sheafification of the sectionwise quotient. -/
theorem presentation_iff (Y : Sheaf (topology J) (Type 1)) :
    Diamond Y ↔ ∃ (ι : Type) (U : ι → Aff p) (v : ∀ i, Sections Y (U i)),
        IsIso (Atlas.comparison Y U v) ∧ ∀ i j, AtlasPair Y (v i) (v j) := by
  simp only [Diamond, Atlas.iso_iff]

end ScottishSixteen.Support.Perf.Space
end
