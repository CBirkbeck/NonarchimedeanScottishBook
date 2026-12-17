module
public import LocalPerfectoid.Questions.Q25.Atlas

/-! # Gluing a pair of open immersions along a common overlap -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid.Binary

open TauCeti TopologicalSpace CategoryTheory PreAdicSpace

variable {X Y U V W : PreAdicSpace.{0}}
    (u : U ⟶ X) (v : V ⟶ X) [IsOpenImmersion u] [IsOpenImmersion v]
    (s : U ⟶ Y) (t : V ⟶ Y)

theorem pair_map (hX : isSheafy X)
    (hc : ∀ x : X, x ∈ Set.range u.base ∨ x ∈ Set.range v.base)
    (he : ∀ {Z : PreAdicSpace.{0}} (i : Z ⟶ U) (j : Z ⟶ V),
      i ≫ u = j ≫ v → i ≫ s = j ≫ t) :
    ∃ f : X ⟶ Y, u ≫ f = s ∧ v ≫ f = t := by
  let A : Bool → PreAdicSpace.{0} := fun b ↦ if b then U else V
  let a : ∀ b, A b ⟶ X := fun b ↦ Bool.rec (motive := fun i ↦ A i ⟶ X) v u b
  let b : ∀ i, A i ⟶ Y := fun i ↦ Bool.rec (motive := fun j ↦ A j ⟶ Y) t s i
  have : ∀ i, IsOpenImmersion (a i) := by
    intro i
    cases i
    · exact (inferInstance : IsOpenImmersion v)
    exact (inferInstance : IsOpenImmersion u)
  have ha : ∀ x : X, ∃ i, x ∈ Set.range (a i).base := by
    intro x
    exact (hc x).elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩)
  suffices ∃ f : X ⟶ Y, ∀ i, a i ≫ f = b i by
    obtain ⟨f, hf⟩ := this
    exact ⟨f, hf true, hf false⟩
  apply Model.assemble_hom a b hX ha
  intro i j Z _ k l e
  cases i <;> cases j
  · rw [(cancel_mono (a false)).mp e]
  · exact (he l k e.symm).symm
  · exact he k l e
  rw [(cancel_mono (a true)).mp e]

theorem pair_ext (hX : isSheafy X)
    (hc : ∀ x : X, x ∈ Set.range u.base ∨ x ∈ Set.range v.base)
    {f g : X ⟶ Y} (hu : u ≫ f = u ≫ g) (hv : v ≫ f = v ≫ g) : f = g := by
  apply hom_ext_of_forall_exists_isOpenImmersion hX
  intro x
  exact (hc x).elim (fun h ↦ ⟨U, u, inferInstance, h, hu⟩) (fun h ↦ ⟨V, v, inferInstance, h, hv⟩)

variable [IsOpenImmersion s] [IsOpenImmersion t]

theorem pair_iso (hX : isSheafy X) (hY : isSheafy Y)
    (hc : ∀ x : X, x ∈ Set.range u.base ∨ x ∈ Set.range v.base)
    (hd : ∀ y : Y, y ∈ Set.range s.base ∨ y ∈ Set.range t.base)
    (he : ∀ {Z : PreAdicSpace.{0}} (i : Z ⟶ U) (j : Z ⟶ V),
      i ≫ u = j ≫ v ↔ i ≫ s = j ≫ t) :
    ∃ e : X ≅ Y, u ≫ e.hom = s ∧ v ≫ e.hom = t := by
  obtain ⟨f, hf, hf'⟩ := pair_map u v s t hX hc fun i j ↦ (he i j).mp
  obtain ⟨g, hg, hg'⟩ := pair_map s t u v hY hd fun i j ↦ (he i j).mpr
  refine ⟨⟨f, g, ?_, ?_⟩, hf, hf'⟩
  · exact pair_ext u v hX hc (by rw [← Category.assoc, hf, hg, Category.comp_id])
      (by rw [← Category.assoc, hf', hg', Category.comp_id])
  exact pair_ext s t hY hd (by rw [← Category.assoc, hg, hf, Category.comp_id])
    (by rw [← Category.assoc, hg', hf', Category.comp_id])

theorem pair_open (hX : isSheafy X) (hY : isSheafy Y)
    (hc : ∀ x : X, x ∈ Set.range u.base ∨ x ∈ Set.range v.base)
    (he : ∀ {Z : PreAdicSpace.{0}} (i : Z ⟶ U) (j : Z ⟶ V),
      i ≫ u = j ≫ v ↔ i ≫ s = j ≫ t) :
    ∃ f : X ⟶ Y, IsOpenImmersion f ∧ u ≫ f = s ∧ v ≫ f = t ∧
      Set.range f.base = Set.range s.base ∪ Set.range t.base := by
  let L : Opens Y := ⟨Set.range s.base ∪ Set.range t.base,
    s.isOpenEmbedding.isOpen_range.union t.isOpenEmbedding.isOpen_range⟩
  let m := Y.ofRestrict L.isOpenEmbedding
  have hm : Set.range m.base = Set.range s.base ∪ Set.range t.base := by
    ext y
    exact ⟨by rintro ⟨z, rfl⟩; exact z.property, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  let a := IsOpenImmersion.lift m s (by rw [hm]; exact Set.subset_union_left)
  let b := IsOpenImmersion.lift m t (by rw [hm]; exact Set.subset_union_right)
  have ha : a ≫ m = s := IsOpenImmersion.lift_fac _ _ _
  have hb : b ≫ m = t := IsOpenImmersion.lift_fac _ _ _
  have hd (y : Y.restrict L.isOpenEmbedding) : y ∈ Set.range a.base ∨ y ∈ Set.range b.base := by
    have hx := Set.mem_range_self (f := m.base) y
    rw [hm] at hx
    rcases hx with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact Or.inl ⟨z, m.isOpenEmbedding.injective ((congrArg (fun k ↦ k.base z) ha).trans hz)⟩
    exact Or.inr ⟨z, m.isOpenEmbedding.injective ((congrArg (fun k ↦ k.base z) hb).trans hz)⟩
  obtain ⟨e, he₁, he₂⟩ := pair_iso u v a b hX (isSheafy_of_isOpenImmersion hY m) hc hd
    (fun i j ↦ by rw [he, ← cancel_mono m, Category.assoc, Category.assoc, ha, hb])
  refine ⟨e.hom ≫ m, inferInstance, by rw [← Category.assoc, he₁, ha],
    by rw [← Category.assoc, he₂, hb], ?_⟩
  rw [← hm]
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    exact Set.mem_range_self (f := m.base) _
  rintro _ ⟨z, rfl⟩
  refine ⟨e.inv.base z, ?_⟩
  exact congrArg (fun k ↦ k.base z) (e.inv_hom_id_assoc m)

omit [IsOpenImmersion s] [IsOpenImmersion t] in
theorem pair_agree (m : W ⟶ U) (n : W ⟶ V) [IsOpenImmersion m]
    (hm : m ≫ u = n ≫ v) (hn : m ≫ s = n ≫ t)
    (h : Set.range u.base ∩ Set.range v.base ⊆ Set.range (m ≫ u).base)
    {Z : PreAdicSpace.{0}} (i : Z ⟶ U) (j : Z ⟶ V)
    (he : i ≫ u = j ≫ v) : i ≫ s = j ≫ t := by
  have hh : Set.range (i ≫ u).base ⊆ Set.range (m ≫ u).base := by
    apply Set.Subset.trans _ h
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨_, rfl⟩, ⟨j.base x, congrArg (fun k ↦ k.base x) he.symm⟩⟩
  let d := IsOpenImmersion.lift (m ≫ u) (i ≫ u) hh
  have hd : d ≫ m ≫ u = i ≫ u := IsOpenImmersion.lift_fac _ _ _
  have h₁ : d ≫ m = i := (cancel_mono u).mp (by rw [Category.assoc, hd])
  have h₂ : d ≫ n = j := (cancel_mono v).mp (by rw [Category.assoc, ← hm, hd, he])
  rw [← h₁, ← h₂, Category.assoc, Category.assoc, hn]

end ScottishTwentyFive.Eventual.Rigid.Binary
end
