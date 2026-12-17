module

public import LocalPerfectoid.Questions.Q18.Labels

/-! # Additive trivializations from global sections -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {L : AbSheaf (S := S)} {U V T Y : Etale S} {N : Type}
namespace Labels

variable (e : Labels L T N) [ConnectedSpace (space T).obj]

def tag : Sections L T ≃ N where
  toFun w := e.coordinates (𝟙 T) w (Classical.arbitrary _)
  invFun n := (e.coordinates (𝟙 T)).symm (LocallyConstant.const _ n)
  left_inv w := by
    apply (e.coordinates (𝟙 T)).injective
    rw [Equiv.apply_symm_apply]
    exact LocallyConstant.ext fun x ↦
      (e.coordinates (𝟙 T) w).isLocallyConstant.apply_eq_of_preconnectedSpace _ _
  right_inv n := by dsimp only; rw [Equiv.apply_symm_apply]; rfl

def standard (a : U ⟶ T) : Sections L U ≃ LocallyConstant (space U).obj (Sections L T) :=
  (e.coordinates a).trans (LocallyConstant.congrRight e.tag.symm)

theorem nat (a : U ⟶ T) (b : V ⟶ U) (w : Sections L U) (v : (space V).obj) :
    e.standard (b ≫ a) (L.obj.map b.op w) v = e.standard a w (base b v) :=
  congrArg e.tag.symm (e.natural _ _ _ _)

theorem standard_map (a : U ⟶ T) (m : Sections L T) (u : (space U).obj) :
    e.standard a (L.obj.map a.op m) u = m := by
  have h := e.nat (𝟙 T) a m u
  rw [Category.comp_id] at h
  refine h.trans ?_
  change e.tag.symm (e.coordinates (𝟙 T) m _) = m
  exact (congrArg e.tag.symm
    ((e.coordinates (𝟙 T) m).isLocallyConstant.apply_eq_of_preconnectedSpace
    _ (Classical.arbitrary _))).trans (e.tag.symm_apply_apply m)

theorem at_label (a : U ⟶ T) (w : Sections L U) (u : (space U).obj)
    (b : V ⟶ U) (h : ∀ v, e.standard a w (base b v) = e.standard a w u) :
    L.obj.map b.op w = L.obj.map (b ≫ a).op (e.standard a w u) := by
  apply (e.standard (b ≫ a)).injective
  apply LocallyConstant.ext
  intro v
  rw [nat, standard_map, h]

theorem add (a : U ⟶ T) (w z : Sections L U) :
    e.standard a (w + z) = e.standard a w + e.standard a z := by
  apply LocallyConstant.ext
  intro u
  let O : Opens (space U).obj := ⟨{v | e.standard a w v = e.standard a w u} ∩
    {v | e.standard a z v = e.standard a z u},
    ((e.standard a w).isLocallyConstant.isOpen_fiber _).inter
      ((e.standard a z).isLocallyConstant.isOpen_fiber _)⟩
  let b := inc U O
  let x : (space (sub U O)).obj := ⟨u, rfl, rfl⟩
  have hi (y : (space (sub U O)).obj) : base b y = y.val := ofRestrict_base_apply _ _ _
  have hw := e.at_label a w u b (fun y ↦ by rw [hi]; exact y.property.1)
  have hz := e.at_label a z u b (fun y ↦ by rw [hi]; exact y.property.2)
  have he := e.nat a b (w + z) x
  rw [map_add, hw, hz, ← map_add, standard_map, hi] at he
  exact he.symm

/-- On a connected base for labels, the group of global sections
determines the group law of the entire trivialization. -/
def additive : Trivialization L T (Sections L T) where
  coordinates a := { e.standard a with map_add' := e.add a }
  natural := e.nat

end Labels

variable {M W : Type} [AddCommGroup M] [AddCommGroup W]

theorem compare_constant (e : Trivialization L T M) (d : Trivialization L U W)
    (a : V ⟶ T) (b : V ⟶ U) (v : (space V).obj) :
    Function.LeftInverse (fun w ↦ e.coordinates a (d.sectionMap b w) v)
      (fun m ↦ d.coordinates b (e.sectionMap a m) v) := by
  intro m
  let f := d.coordinates b (e.sectionMap a m)
  let O : Opens (space V).obj := ⟨{x | f x = f v}, f.isLocallyConstant.isOpen_fiber _⟩
  let i := inc V O
  let x : (space (sub V O)).obj := ⟨v, rfl⟩
  have hi (y : (space (sub V O)).obj) : i.hom.left.hom.base y = y.val := ofRestrict_base_apply _ _ _
  have h : L.obj.map i.op (e.sectionMap a m) = L.obj.map i.op (d.sectionMap b (f v)) := by
    apply (d.coordinates (i ≫ b)).injective
    apply LocallyConstant.ext
    intro y
    rw [d.natural, d.natural, d.section_eq, hi]
    exact y.property
  have he := congrArg (fun t ↦ e.coordinates (i ≫ a) t x) h
  dsimp only at he
  rw [e.natural, e.natural, e.section_eq, hi] at he
  exact he.symm

def compare (e : Trivialization L T M) (d : Trivialization L U W)
    (a : V ⟶ T) (b : V ⟶ U) (v : (space V).obj) : M ≃+ W where
  toFun m := d.coordinates b (e.sectionMap a m) v
  invFun w := e.coordinates a (d.sectionMap b w) v
  left_inv := compare_constant e d a b v
  right_inv := compare_constant d e b a v
  map_add' m n := by rw [map_add, map_add]; rfl

def relabel (e : Trivialization L T M) (φ : M ≃+ W) : Trivialization L T W where
  coordinates a := {
    (e.coordinates a).toEquiv.trans (LocallyConstant.congrRight φ.toEquiv) with
    map_add' := fun x y ↦ LocallyConstant.ext fun v ↦ by
      change φ (e.coordinates a (x + y) v) = φ (e.coordinates a x v) + φ (e.coordinates a y v)
      rw [map_add]; exact map_add φ _ _ }
  natural _ _ _ _ := congrArg φ (e.natural _ _ _ _)

end ScottishEighteen.Affinoid.Site
end
