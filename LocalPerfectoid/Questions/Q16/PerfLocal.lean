module
public import LocalPerfectoid.Questions.Q16.PerfGenerators
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.GlueMorphisms

/-! # Affinoid charts of open subspaces and detection of maps -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Space
open CategoryTheory TauCeti TauCeti.PreAdicSpace.IsOpenImmersion TopologicalSpace

variable {p : ℕ} [Fact p.Prime] (T : Space p)
    {W : PreAdicSpace.{0}} {R : AdicSpace.{0}}

/-- Arbitrarily small open affinoid perfectoid charts. -/
theorem chart (O : Opens T.adic.obj) (x : T.adic.obj) (hx : x ∈ O) :
    ∃ (X : Aff p) (f : X.space ⟶ T.adic), PreAdicSpace.IsOpenImmersion f.hom ∧
      x ∈ Set.range f.hom.base ∧ Set.range f.hom.base ⊆ (O : Set T.adic.obj) := by
  obtain ⟨U, i, hi, y, rfl⟩ := T.cover x
  let V : Opens U.space.obj := ⟨i.hom.base ⁻¹' O, O.isOpen.preimage i.hom.base.hom.continuous⟩
  obtain ⟨X, g, hg, hy, hs⟩ := rational_immersion U V y hx
  let k := (Perf.forget p).map g
  refine ⟨X, k ≫ i, @PreAdicSpace.IsOpenImmersion.comp _ _ _ k.hom i.hom hg hi, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hy
    exact ⟨z, congrArg i.hom.base hz⟩
  · rintro _ ⟨z, rfl⟩
    exact hs ⟨z, rfl⟩

theorem ext_open (m : W ⟶ T.adic.obj) [PreAdicSpace.IsOpenImmersion m]
    {f g : W ⟶ R.obj} (h : ∀ (A : Aff p) (k : A.space.obj ⟶ W), k ≫ f = k ≫ g) :
    f = g := by
  apply PreAdicSpace.hom_ext_of_forall_exists_isOpenImmersion
    (PreAdicSpace.isSheafy_of_isOpenImmersion T.adic.property.isSheafy m)
  intro x
  obtain ⟨A, u, hu, ⟨y, hy⟩, hs⟩ := T.chart ⟨_, m.isOpenEmbedding.isOpen_range⟩ (m.base x) ⟨x, rfl⟩
  let l := lift m u.hom hs
  refine ⟨_, l, isOpenImmersion_lift _ _ hs, ⟨y, m.isOpenEmbedding.injective ?_⟩, h A l⟩
  change (l ≫ m).base y = _
  rw [show l ≫ m = u.hom from lift_fac _ _ hs, hy]

theorem ext_affine {f g : T.adic ⟶ R} (h : ∀ (A : Aff p) (k : A.space ⟶ T.adic),
    k ≫ f = k ≫ g) : f = g := by
  apply ObjectProperty.hom_ext
  apply ext_open (R := R) T (𝟙 _)
  intro A k
  exact congrArg (fun z ↦ z.hom) (h A (ObjectProperty.homMk k))

/-- Equality of local sections can be checked on affinoid tests. -/
theorem sections_ext {J : GrothendieckTopology (Aff p)} {Y : Sheaf (topology J) (Type 1)}
    {x y : Y.obj.obj (.op T)}
    (h : ∀ (A : Aff p) (k : (affine p).obj A ⟶ T), Y.obj.map k.op x = Y.obj.map k.op y) :
    x = y := by
  apply (Y.property.isSheafFor _ ((affine p).is_cover_of_isCoverDense
    (topology J) T)).isSeparatedFor.ext
  rintro U _ ⟨⟨X, u, v, rfl⟩⟩
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h X v]

end ScottishSixteen.Support.Perf.Space
end
