module
public import LocalPerfectoid.Questions.Q18.FullSystem

/-! # Trivializations and induced fibre maps on arbitrary small étale tests -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open Frames

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {U V W X Y Z : Etale S} {P : (Etale S)ᵒᵖ ⥤ Type}

variable {L K : AbSheaf (S := S)} {M N : Type} [AddCommGroup M] [AddCommGroup N]

section
variable [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]

/-- Any trivializing family still meets every point after passing to an
arbitrary small étale test, without assuming fibre products in the site. -/
theorem trivial_at [Finite M] (h : FiniteLocal L M) (Z : Etale S) (z : (space Z).obj) :
    ∃ (T : Etale S) (u : T ⟶ Z) (t : (space T).obj),
      base u t = z ∧ Nonempty (Trivialization L T M) := by
  obtain ⟨Y, y, hy, ⟨e⟩⟩ := h (Z.obj.hom.hom.base z)
  obtain ⟨A, B, l, s, _, _, hl, -, hp, hs, hq, hf⟩ := Chart.dominance (A := std S) (etale Y) y
  rw [hy] at hp
  obtain ⟨V, F, D, v, f, q, i, k, hF, hD, hv, hf', hi, -, ⟨d, hd⟩, hq', he⟩ :=
    test_chart hl.immersion (etale Z) z hp
  have ha : Good l (morphism (i.comp q)) :=
    ⟨V, F, v, f, q, morphism i, hF, hv, hf', hi, hq', morphism_comp i q⟩
  obtain ⟨E, u, j, -, -, hsur, sq⟩ := Chart.pull_full (i.comp q) s hs
  obtain ⟨c, hc⟩ := hsur hq d
  have h₁ : morphism j ≫ morphism s ≫ morphism l =
      (morphism u ≫ morphism (i.comp q)) ≫ morphism l := by rw [sq.w, Category.assoc]
  have h₂ : (morphism u ≫ k) ≫ Z.obj.hom =
      (morphism u ≫ morphism (i.comp q)) ≫ morphism l := by
    rw [Category.assoc, he, morphism_comp, Category.assoc, Category.assoc]
  obtain ⟨W, a, b, ha', ⟨w, hw⟩, hb⟩ :=
    Chart.factors_pull (morphism j) h₁ (p := c) (hf _)
  let ht := (ha.pull hs sq).et.isOpenImmersion_comp a
  let r : object ht ⟶ Z := over (a ≫ morphism u ≫ k)
    ((Category.assoc a _ _).trans (congrArg (a ≫ ·) h₂))
  let t : object ht ⟶ Y := over b hb
  refine ⟨_, r, w, ?_, ⟨e.pull t⟩⟩
  change (a.hom ≫ (morphism u).hom ≫ k.hom).base w = _
  rw [PreAdicSpace.comp_base_apply, hw, PreAdicSpace.comp_base_apply]
  exact (congrArg k.hom.base hc).trans hd

end

def fibreMap (f : L ⟶ K) (e : Trivialization L U M) (g : Trivialization K U N)
    (x : (space U).obj) : M →+ N where
  toFun m := g.coordinates (𝟙 U) (f.hom.app (op U) (e.sectionMap (𝟙 U) m)) x
  map_zero' := by rw [map_zero, map_zero, map_zero]; rfl
  map_add' _ _ := by rw [map_add, map_add, map_add]; rfl

theorem apply_fibreMap (f : L ⟶ K) (e : Trivialization L U M) (g : Trivialization K U N)
    (x : (space U).obj) (w : Sections L U) :
    fibreMap f e g x (e.coordinates (𝟙 U) w x) =
      g.coordinates (𝟙 U) (f.hom.app (op U) w) x := by
  let v := e.coordinates (𝟙 U) w
  let O : Opens (space U).obj := ⟨{y | v y = v x}, v.isLocallyConstant.isOpen_fiber _⟩
  let i := inc U O
  let y : (space (sub U O)).obj := ⟨x, rfl⟩
  have hi (z : (space (sub U O)).obj) : i.hom.left.hom.base z = z.val := ofRestrict_base_apply _ _ _
  have h : L.obj.map i.op (e.sectionMap (𝟙 U) (v x)) = L.obj.map i.op w := by
    apply (e.coordinates (i ≫ 𝟙 U)).injective
    apply LocallyConstant.ext
    intro z
    rw [e.natural, e.natural, e.section_eq, hi]
    exact Eq.symm z.property
  have hm : K.obj.map i.op (f.hom.app (op U) (e.sectionMap (𝟙 U) (v x))) =
      K.obj.map i.op (f.hom.app (op U) w) := by
    rw [← AddCommGrpCat.comp_apply, ← f.hom.naturality, AddCommGrpCat.comp_apply, h,
      ← AddCommGrpCat.comp_apply, f.hom.naturality, AddCommGrpCat.comp_apply]
  have he := congrArg (fun t ↦ g.coordinates (i ≫ 𝟙 U) t y) hm
  dsimp only at he
  rw [g.natural, g.natural, hi] at he
  exact he

/-- The weak local lifting hypothesis suffices since all images of the
finitely many constants are simultaneously constant near a given point. -/
theorem fibreMap_surjective [Finite M] (f : L ⟶ K) (hf : HasLocalLifts f)
    (e : Trivialization L U M) (g : Trivialization K U N) (x : (space U).obj) :
    Function.Surjective (fibreMap f e g x) := by
  intro v
  let O : Opens (space U).obj := ⟨⋂ m, {y | fibreMap f e g y m = fibreMap f e g x m},
    isOpen_iInter_of_finite fun m ↦
      (g.coordinates (𝟙 U)
      (f.hom.app (op U) (e.sectionMap (𝟙 U) m))).isLocallyConstant.isOpen_fiber _⟩
  let i := inc U O
  have hn : Nonempty (space (sub U O)).obj := ⟨⟨x, Set.mem_iInter.mpr fun m ↦ rfl⟩⟩
  obtain ⟨V, a, w, ⟨u⟩, hw⟩ := hf _ hn (K.obj.map i.op (g.sectionMap (𝟙 U) v))
  obtain ⟨W, b, m, ⟨t⟩, hb⟩ := e.constant_somewhere (a ≫ i) u w
  let c := b ≫ a ≫ i
  have h : L.obj.map c.op (e.sectionMap (𝟙 U) m) = L.obj.map b.op w := by
    rw [e.section_natural, Category.comp_id, hb]
  have hh : K.obj.map c.op (f.hom.app (op U) (e.sectionMap (𝟙 U) m)) =
      K.obj.map c.op (g.sectionMap (𝟙 U) v) := by
    rw [← AddCommGrpCat.comp_apply, ← f.hom.naturality, AddCommGrpCat.comp_apply, h,
      ← AddCommGrpCat.comp_apply, f.hom.naturality, AddCommGrpCat.comp_apply, hw]
    unfold c
    rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp,
      AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply]
  have he := congrArg (fun s ↦ g.coordinates (c ≫ 𝟙 U) s t) hh
  dsimp only at he
  rw [g.natural, g.natural, g.section_eq] at he
  have ht : base c t ∈ O := by
    unfold c
    rw [base_apply, base_apply]
    exact (range_inc U O).le (Set.mem_range_self _)
  have h' : fibreMap f e g (base c t) m = fibreMap f e g x m := Set.mem_iInter.mp ht m
  exact ⟨m, h'.symm.trans he⟩

end ScottishEighteen.Affinoid.Site
end
