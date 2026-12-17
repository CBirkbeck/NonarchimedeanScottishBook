module

public import LocalPerfectoid.Questions.Q18.RepresentLocal

/-! # Representing a section on a given test object -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {X Y Z U T W : Etale S} {P : (Etale S)ᵒᵖ ⥤ Type} {z : P.obj (op Y)}

def Works (Z : Etale S) (P : (Etale S)ᵒᵖ ⥤ Type) (z : P.obj (op Y)) : Prop :=
  ∀ w : P.obj (op Z), ∃! t : Z ⟶ Y, P.map t.op z = w

theorem Above.descend (h : Above X P z) (hp : Presieve.IsSheaf (etaleSite S) P)
    (a : T ⟶ X) (i : T ⟶ Z) (hi : Function.Surjective (base i))
    (p q : U ⟶ T) (he : p ≫ i = q ≫ i)
    (hd : ∀ t : T ⟶ Y, p ≫ t = q ≫ t → ∃! l : Z ⟶ Y, i ≫ l = t) :
    Works Z P z := by
  have hc : Sieve.ofArrows (fun _ : Unit ↦ T) (fun _ ↦ i) ∈ etaleSite S Z := by
    apply Precoverage.generate_mem_toGrothendieck
    rw [Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff]
    exact fun y ↦ ⟨(), hi y⟩
  intro w
  obtain ⟨b, hb, hu⟩ := h a (P.map i.op w)
  obtain ⟨l, hl, hl'⟩ := hd b (by
    refine (h (p ≫ a) (P.map (p ≫ i).op w)).unique ?_ ?_
    · rw [op_comp, op_comp, P.map_comp, P.map_comp, types_comp_apply, types_comp_apply, hb]
    · rw [he, op_comp, op_comp, P.map_comp, P.map_comp, types_comp_apply, types_comp_apply, hb])
  refine ⟨l, (hp.isSheafFor _ hc).isSeparatedFor.ext ?_, fun t ht ↦ hl' t (hu _ ?_)⟩
  · rintro _ _ ⟨_⟩
    rw [← types_comp_apply, ← P.map_comp, ← op_comp, hl]
    exact hb
  · dsimp only at ht ⊢
    rw [op_comp, P.map_comp, types_comp_apply, ht]

def LocalWorks (T : Etale S) (P : (Etale S)ᵒᵖ ⥤ Type) (z : P.obj (op Y)) : Prop :=
  ∀ ⦃Z : Etale S⦄ (_ : Z ⟶ T) (x : (space Z).obj),
    ∃ (D : Etale S) (i : D ⟶ Z), Imm i ∧ x ∈ Set.range (base i) ∧ Works D P z

theorem LocalWorks.unique (h : LocalWorks T P z) (u : Z ⟶ T) {a b : Z ⟶ Y}
    (e : P.map a.op z = P.map b.op z) : a = b := by
  apply over_ext
  apply PreAdicSpace.hom_ext_of_forall_exists_isOpenImmersion (space Z).property.isSheafy
  intro x
  obtain ⟨D, i, hi, hx, hd⟩ := h u x
  have eh : i ≫ a = i ≫ b := (hd (P.map i.op (P.map b.op z))).unique
    (by rw [op_comp, P.map_comp, types_comp_apply, e])
      (by rw [op_comp, P.map_comp, types_comp_apply])
  exact ⟨_, (adic i).hom, hi, hx, congrArg (fun t ↦ (adic t).hom) eh⟩

theorem LocalWorks.global (h : LocalWorks T P z) (hp : Presieve.IsSheaf (etaleSite S) P)
    (u : Z ⟶ T) : Works Z P z := by
  intro w
  choose D i hi hx hd using h u
  let O (x : (space Z).obj) : Opens (space Z).obj :=
    ⟨Set.range (base (i x)), (hi x).base_open.isOpen_range⟩
  have ho (x : (space Z).obj) : x ∈ O x := hx x
  have hc : ⨆ x, O x = ⊤ := eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, ho x⟩
  choose k hk using fun x ↦ factor (i := i x) (inc Z (O x))
    (by rw [range_inc]; exact Set.Subset.rfl)
  choose d hd' using fun x ↦ (hd x (P.map (i x).op w)).exists
  let b x := k x ≫ d x
  have hb x : P.map (b x).op z = P.map (inc Z (O x)).op w := by
    unfold b
    rw [op_comp, P.map_comp, types_comp_apply, hd', ← types_comp_apply, ← P.map_comp, ← op_comp, hk]
  obtain ⟨l, hl⟩ := glue_maps O hc b (by
    intro p q W r s e
    apply h.unique (r ≫ inc Z (O p) ≫ u)
    rw [op_comp (f := r) (g := b p), op_comp (f := s) (g := b q), P.map_comp, P.map_comp,
      types_comp_apply, types_comp_apply, hb, hb,
      ← types_comp_apply, ← P.map_comp, ← op_comp, ← types_comp_apply, ← P.map_comp, ← op_comp, e])
  have hr : Sieve.ofArrows (fun x ↦ sub Z (O x)) (fun x ↦ inc Z (O x)) ∈ etaleSite S Z := by
    apply Precoverage.generate_mem_toGrothendieck
    rw [Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff]
    intro x
    exact ⟨x, show x ∈ Set.range (base (inc Z (O x))) by rw [range_inc]; exact ho x⟩
  have he : P.map l.op z = w := by
    refine (hp.isSheafFor _ hr).isSeparatedFor.ext ?_
    rintro _ _ ⟨x⟩
    rw [← types_comp_apply, ← P.map_comp, ← op_comp, hl]
    exact hb x
  exact ⟨l, he, fun t ht ↦ h.unique u (ht.trans he.symm)⟩

end ScottishEighteen.Affinoid.Site
end
