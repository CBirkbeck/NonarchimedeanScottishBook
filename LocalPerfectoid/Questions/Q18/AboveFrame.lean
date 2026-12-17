module

public import LocalPerfectoid.Questions.Q18.FrameCross

/-! # Universal frames above a trivializing cover -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open Frames FibreSite AlgebraicGeometry

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {L : AbSheaf (S := S)} {U V Z : Etale S} {p d n : ℕ}
    [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]
    {T W C : Covers S}

theorem equal_open (e : Trivialization L (obj T) (Vectors p d n))
    (a : C ⟶ T) (k : U ⟶ obj C) (u v : Fin d → Sections L (obj C))
    (he : ∀ j, L.obj.map k.op (u j) = L.obj.map k.op (v j)) :
    ∃ (D : Covers S) (i : D ⟶ C) (m : U ⟶ obj D), m ≫ lift i = k ∧
      ∀ j, L.obj.map (lift i).op (u j) = L.obj.map (lift i).op (v j) := by
  let w j := u j - v j
  let A := ⋂ j, {y | e.coordinates (lift a) (w j) y = 0}
  have hc : IsClopen A := isClopen_iInter_of_finite fun j ↦
    (e.coordinates (lift a) (w j)).isLocallyConstant.isClopen_fiber _
  obtain ⟨D, i, hi, hr⟩ := finite_open C ⟨A, hc.2⟩ hc.1
  have h : Set.range (base k) ⊆ Set.range (base (lift i)) := by
    rw [hr]
    rintro _ ⟨x, rfl⟩
    apply Set.mem_iInter.mpr
    intro j
    change e.coordinates (lift a) (w j) (base k x) = 0
    rw [← e.natural]
    unfold w
    rw [map_sub, he, sub_self, map_zero]
    rfl
  obtain ⟨m, hm⟩ := factor k h
  refine ⟨D, i, m, hm, fun j ↦ sub_eq_zero.mp ?_⟩
  rw [← map_sub]
  apply (e.coordinates (lift i ≫ lift a)).injective
  apply LocallyConstant.ext
  intro y
  rw [map_zero, e.natural]
  have h' : base (lift i) y ∈ A := hr.le (Set.mem_range_self y)
  exact Set.mem_iInter.mp h' j

theorem separate_tuple (e : Trivialization L (obj T) (Vectors p d n))
    (w : Fin d → Sections L (obj W))
    (h : ∀ ⦃C : Covers S⦄ (b c : C ⟶ W), (∀ j, L.obj.map (lift b).op (w j) =
      L.obj.map (lift c).op (w j)) → b = c)
    (a : U ⟶ obj T) (b c : U ⟶ obj W)
    (he : ∀ j, L.obj.map b.op (w j) = L.obj.map c.op (w j)) : b = c := by
  obtain ⟨D, f, g, u, rfl, rfl⟩ := common b c
  obtain ⟨C, i, l, k, -, rfl⟩ := common a u
  have hb : (k ≫ lift l) ≫ lift f = k ≫ lift (l ≫ f) := by
    unfold lift
    rw [Category.assoc, Functor.map_comp]
  have hc : (k ≫ lift l) ≫ lift g = k ≫ lift (l ≫ g) := by
    unfold lift
    rw [Category.assoc, Functor.map_comp]
  rw [hb, hc] at he ⊢
  obtain ⟨V, t, m, hm, ht⟩ := equal_open e i k
    (fun j ↦ L.obj.map (lift (l ≫ f)).op (w j))
    (fun j ↦ L.obj.map (lift (l ≫ g)).op (w j)) (fun j ↦ by
      simpa only [op_comp, L.obj.map_comp, AddCommGrpCat.comp_apply] using he j)
  have h' : t ≫ l ≫ f = t ≫ l ≫ g := h _ _ (fun j ↦ by
    simpa only [lift, Functor.map_comp, op_comp, AddCommGrpCat.comp_apply] using ht j)
  rw [← hm, Category.assoc, Category.assoc]
  unfold lift
  rw [← Functor.map_comp, ← Functor.map_comp, h']

theorem above_of_constant (e : Trivialization L (obj T) (Vectors p d n))
    (w : FullFrame L p d n (obj W))
    (h : ∀ ⦃C : Covers S⦄ (b c : C ⟶ W), (∀ j, L.obj.map (lift b).op (w.val j) =
      L.obj.map (lift c).op (w.val j)) → b = c)
    (hc : ∀ m, IsBasis p n m → ∃ f : T ⟶ W, ∀ j : Fin d,
      L.obj.map (lift f).op (w.val j) = e.sectionMap (𝟙 _) (m j)) :
    Above (obj T) (frames L p d n) (Y := obj W) w := by
  intro U a v
  let z : FullFrame L p d n U := v
  have hz (x : (space U).obj) := test_point e a z x
  choose O ho hx hO using label_open e a z.val
  choose f hf using fun x ↦ hc _ (hz x)
  let i x := inc U (O x)
  let b x := (i x ≫ a) ≫ lift (f x)
  have hb x j : L.obj.map (b x).op (w.val j) = L.obj.map (i x).op (z.val j) := by
    unfold b
    rw [op_comp, L.obj.map_comp, AddCommGrpCat.comp_apply, hf, e.section_natural, Category.comp_id]
    exact (hO x (i x) (range_inc _ _).le j).symm
  have H : ⨆ x, O x = ⊤ := eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩
  obtain ⟨k, hk⟩ := glue_maps O H b (by
    intro x y V r s eq
    apply separate_tuple e w.val h (r ≫ i x ≫ a)
    intro j
    rw [op_comp (f := r) (g := b x), op_comp (f := s) (g := b y), L.obj.map_comp, L.obj.map_comp,
      AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, hb, hb, ← AddCommGrpCat.comp_apply,
      ← L.obj.map_comp, ← op_comp, ← AddCommGrpCat.comp_apply, ← L.obj.map_comp, ← op_comp]
    exact congrArg (fun l ↦ L.obj.map l.op (z.val j)) eq)
  have hz' (j : Fin d) : L.obj.map k.op (w.val j) = z.val j := by
    have hcov : Sieve.ofArrows (fun x ↦ sub U (O x)) i ∈ etaleSite S U := by
      apply Precoverage.generate_mem_toGrothendieck
      rw [Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff]
      intro x
      exact ⟨x, show x ∈ Set.range (base (inc U (O x))) by rw [range_inc]; exact hx x⟩
    apply ((forget_sheaf L).isSheafFor _ hcov).isSeparatedFor.ext
    rintro _ _ ⟨x⟩
    change L.obj.map (inc U (O x)).op (L.obj.map k.op (w.val j)) = _
    rw [← AddCommGrpCat.comp_apply, ← L.obj.map_comp, ← op_comp, hk]
    exact hb x j
  refine ⟨k, Subtype.ext (funext hz'), fun t ht ↦ separate_tuple e w.val h a t k ?_⟩
  intro j
  exact (congrArg (fun y : FullFrame L p d n U ↦ y.val j) ht).trans (hz' j).symm

end ScottishEighteen.Affinoid.Site
end
