module
public import LocalPerfectoid.Questions.Q16.LocalAtlas

/-! # Coherent choices of sections in invariant targets -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Orbit
open CategoryTheory Opposite Site

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {G : Type} [Group G] {X : Sheaf J (Type 1)}
    (D : Sheaf J (Type 1) → Prop) (ρ : G →* End X)

/-- One invariant map into the class of targets. -/
structure Probe where
  target : Sheaf J (Type 1)
  mem : D target
  map : X ⟶ target
  invariant : ∀ g, (ρ g).asHom ≫ map = map

/-- A coherent choice of values for every invariant map on one test. -/
@[ext] structure Response (U : C) where
  get : ∀ f : Probe D ρ, f.target.obj.obj (op U)
  coh : ∀ (f g : Probe D ρ) (h : f.target ⟶ g.target), f.map ≫ h = g.map →
    h.hom.app (op U) (get f) = get g

/-- The categorical quotient problem in the full class of targets. -/
def HasQuotient : Prop :=
  ∃ q : Probe D ρ, ∀ f : Probe D ρ, ∃! g : q.target ⟶ f.target, q.map ≫ g = f.map

variable {D ρ} {U V W : C}

namespace Response

def res (a : Response D ρ U) (u : V ⟶ U) : Response D ρ V where
  get f := f.target.obj.map u.op (a.get f)
  coh f g h hh := by rw [h.hom.naturality_apply, a.coh f g h hh]

theorem res_comp (a : Response D ρ U) (u : V ⟶ U) (v : W ⟶ V) :
    a.res (v ≫ u) = (a.res u).res v := by
  ext f
  change f.target.obj.map _ _ = _
  rw [op_comp, CategoryTheory.Functor.map_comp]
  rfl

theorem res_id (a : Response D ρ U) : a.res (𝟙 U) = a := by
  ext f
  change f.target.obj.map _ _ = _
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The kernel of this assignment is the intersection of the kernels
of all invariant maps into the specified targets. -/
def taut (x : X.obj.obj (op U)) : Response D ρ U where
  get f := f.map.hom.app _ x
  coh _ _ _ e := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun m ↦ m.hom) e) (op U)) x

theorem kernel (x y : X.obj.obj (op U)) :
    taut (D := D) (ρ := ρ) x = taut y ↔
      ∀ f : Probe D ρ, f.map.hom.app _ x = f.map.hom.app _ y :=
  ⟨fun e f ↦ congrArg (fun a ↦ a.get f) e, fun h ↦ Response.ext (funext h)⟩

theorem sep (S : Sieve U) (hS : S ∈ J U) {x y : Response D ρ U}
    (h : ∀ (V : C) (u : V ⟶ U), S u → x.res u = y.res u) : x = y := by
  ext f
  apply (f.target.property.isSheafFor _ hS).isSeparatedFor.ext
  intro V u hu
  exact congrArg (fun a ↦ a.get f) (h V u hu)

theorem glue (S : Sieve U) (hS : S ∈ J U)
    (a : ∀ (V : C) (u : V ⟶ U), S u → Response D ρ V)
    (ha : ∀ (V W : C) (u : V ⟶ U) (v : W ⟶ V) (hu : S u),
      a W (v ≫ u) (S.downward_closed hu v) = (a V u hu).res v) :
    ∃ x : Response D ρ U, ∀ (V : C) (u : V ⟶ U) (hu : S u), x.res u = a V u hu := by
  have H (f : Probe D ρ) : ∃ z : f.target.obj.obj (op U),
      ∀ (V : C) (u : V ⟶ U) (hu : S u), f.target.obj.map u.op z = (a V u hu).get f := by
    let t : Presieve.FamilyOfElements f.target.obj S.arrows :=
      fun V u hu ↦ (a V u hu).get f
    have ht : t.Compatible := by
      rw [Presieve.compatible_iff_sieveCompatible]
      intro V W u v hu
      exact congrArg (fun s ↦ s.get f) (ha V W u v hu)
    exact ⟨_, fun _ u hu ↦ (f.target.property.isSheafFor _ hS).valid_glue ht u hu⟩
  choose z hz using H
  have hc (f g : Probe D ρ) (h : f.target ⟶ g.target) (e : f.map ≫ h = g.map) :
      h.hom.app (op U) (z f) = z g := by
    apply (g.target.property.isSheafFor _ hS).isSeparatedFor.ext
    intro V u hu
    rw [← h.hom.naturality_apply, hz f V u hu, hz g V u hu]
    exact (a V u hu).coh f g h e
  exact ⟨⟨z, hc⟩, fun V u hu ↦ Response.ext (funext fun f ↦ hz f V u hu)⟩

variable {ι : Type} {A : ι → C} (s : ∀ i, Response D ρ (A i))

/-- A covering family of responses, expressed by local lifts. -/
def Covers : Prop :=
  ∀ (U : C) (x : Response D ρ U), ∃ S : Sieve U, S ∈ J U ∧
    ∀ (V : C) (u : V ⟶ U), S u → ∃ i, ∃ t : V ⟶ A i, x.res u = (s i).res t

theorem Covers.small (h : Covers s) (U : C) : Small.{1} (Response D ρ U) := by
  let E (x : Response D ρ U) (V : C) (u : V ⟶ U) (i : ι) (t : V ⟶ A i) :=
    x.res u = (s i).res t
  apply small_of_injective.{1, 1, 2} (f := E)
  intro x y he
  obtain ⟨S, hS, H⟩ := h U x
  apply sep S hS
  intro V u hu
  obtain ⟨i, t, ht⟩ := H V u hu
  have hy : E y V u i t := by rw [← he]; exact ht
  exact ht.trans hy.symm

end Response

namespace Probe

variable (q : Probe D ρ) (h : ∀ f : Probe D ρ, ∃! g : q.target ⟶ f.target, q.map ≫ g = f.map)

include h in
/-- On a categorical quotient, coherent choices are exactly ordinary
sections, recovered by evaluating at the quotient map. -/
theorem bijective (U : C) :
    Function.Bijective (fun a : Response D ρ U ↦ a.get q) := by
  unfold ExistsUnique at h
  choose d hd hd' using h
  constructor
  · intro a b he
    ext f
    rw [← a.coh q f _ (hd f), ← b.coh q f _ (hd f), show a.get q = b.get q from he]
  · intro x
    have hc (f g : Probe D ρ) (k : f.target ⟶ g.target) (hk : f.map ≫ k = g.map) :
        k.hom.app _ ((d f).hom.app (op U) x) = (d g).hom.app _ x := by
      have e := hd' g (d f ≫ k) (by change q.map ≫ d f ≫ k = g.map; rw [← Category.assoc, hd, hk])
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (fun m ↦ m.hom) e) (op U)) x
    refine ⟨⟨fun f ↦ (d f).hom.app _ x, hc⟩, ?_⟩
    change (d q).hom.app _ x = x
    rw [← hd' q (𝟙 _) (Category.comp_id _)]
    rfl

end Probe
end ScottishSixteen.Support.Orbit
end
