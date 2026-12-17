module

public import LocalPerfectoid.Questions.Q18.Locus

/-! # Comparing two local representations over their intersection -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {T L D U V W Z : Etale S} {P : (Etale S)ᵒᵖ ⥤ Type}
    {f : L ⟶ T} {g : D ⟶ T} {x : P.obj (op L)} {y : P.obj (op D)}
    {A B : Set (space T).obj}

theorem Universal.on_target {l : U ⟶ T} [Imm l] {a : L ⟶ U}
    (h : Universal a P x) : On (a ≫ l) P x (Set.range (base l)) := by
  intro Z t ht z
  obtain ⟨k, hk⟩ := factor t ht
  obtain ⟨b, ⟨hb, hb'⟩, hu⟩ := h k z
  have := mono l
  exact ⟨b, ⟨by rw [← Category.assoc, hb, hk], hb'⟩, fun j hj ↦
    hu j ⟨(cancel_mono l).mp (by rw [Category.assoc, hj.1, hk]), hj.2⟩⟩

theorem range_comp {u : Z ⟶ L} (he : Set.range (base u) = base f ⁻¹' B) :
    Set.range (base (u ≫ f)) ⊆ B := by
  rintro _ ⟨z, rfl⟩
  rw [base_apply]
  exact show base u z ∈ base f ⁻¹' B from he ▸ Set.mem_range_self _

theorem cross_arrow (h : On g P y B) (hf : Set.range (base f) ⊆ A)
    {u : Z ⟶ L} {v : W ⟶ D} [Imm v]
    (hu : Set.range (base u) = base f ⁻¹' B) (hv : Set.range (base v) = base g ⁻¹' A)
    (x : P.obj (op L)) :
    ∃ j : Z ⟶ W, (j ≫ v) ≫ g = u ≫ f ∧ P.map (j ≫ v).op y = P.map u.op x := by
  obtain ⟨k, ⟨hk, hk'⟩, -⟩ := h (u ≫ f) (range_comp hu) (P.map u.op x)
  have hr : Set.range (base k) ⊆ Set.range (base v) := by
    rw [hv]
    rintro _ ⟨z, rfl⟩
    rw [Set.mem_preimage, ← base_apply, hk, base_apply]
    exact hf (Set.mem_range_self _)
  obtain ⟨j, hj⟩ := factor k hr
  exact ⟨j, by rw [hj, hk], by rw [hj, hk']⟩

theorem cross_triangle (h : On f P x A) (hf : Set.range (base f) ⊆ A)
    {u : Z ⟶ L} {v : W ⟶ D} [Imm u] {i : Z ⟶ W} {j : W ⟶ Z}
    (hi : (i ≫ v) ≫ g = u ≫ f) (hi' : P.map (i ≫ v).op y = P.map u.op x)
    (hj : (j ≫ u) ≫ f = v ≫ g) (hj' : P.map (j ≫ u).op x = P.map v.op y) :
    i ≫ j = 𝟙 Z := by
  have := mono u
  apply (cancel_mono u).mp
  rw [Category.id_comp, Category.assoc]
  have hu : Set.range (base (u ≫ f)) ⊆ A := by
    rintro _ ⟨z, rfl⟩
    rw [base_apply]
    exact hf (Set.mem_range_self _)
  refine (h _ hu _).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩
  · rw [Category.assoc, hj, ← Category.assoc, hi]
  · rw [op_comp, P.map_comp, types_comp_apply, hj', ← hi', op_comp, P.map_comp, types_comp_apply]

theorem cross (h : On f P x A) (k : On g P y B)
    (hf : Set.range (base f) ⊆ A) (hg : Set.range (base g) ⊆ B)
    {u : Z ⟶ L} {v : W ⟶ D} [Imm u] [Imm v]
    (hu : Set.range (base u) = base f ⁻¹' B) (hv : Set.range (base v) = base g ⁻¹' A) :
    ∃ w : Z ⟶ D, Imm w ∧ Set.range (base w) = base g ⁻¹' A ∧
      w ≫ g = u ≫ f ∧ P.map w.op y = P.map u.op x := by
  obtain ⟨i, hi, hi'⟩ := cross_arrow k hf hu hv x
  obtain ⟨j, hj, hj'⟩ := cross_arrow h hg hv hu y
  have h₁ : i ≫ j = 𝟙 Z := cross_triangle h hf hi hi' hj hj'
  have h₂ : j ≫ i = 𝟙 W := cross_triangle k hg hj hj' hi hi'
  have : IsIso (adic i).hom :=
    ⟨(adic j).hom, congrArg (fun t ↦ (adic t).hom) h₁, congrArg (fun t ↦ (adic t).hom) h₂⟩
  refine ⟨i ≫ v, ?_, ?_, hi, hi'⟩
  · change PreAdicSpace.IsOpenImmersion ((adic i).hom ≫ (adic v).hom)
    infer_instance
  · rw [← hv]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨base i z, (base_apply _ _ _).symm⟩
    · rintro ⟨z, rfl⟩
      refine ⟨base j z, ?_⟩
      rw [base_apply, ← base_apply j i, h₂]
      exact congrArg (base v) (PreAdicSpace.id_base_apply _ z)

theorem glue_sections (h : Presieve.IsSheaf (etaleSite S) P) {i : L ⟶ V} {j : D ⟶ V}
    [Imm i] [Imm j] {u : Z ⟶ L} {v : Z ⟶ D} [Imm u]
    (H : Overlap (adic i).hom (adic j).hom (adic u).hom (adic v).hom)
    (hc : Set.range (base i) ∪ Set.range (base j) = Set.univ)
    (he : P.map u.op x = P.map v.op y) :
    ∃ z : P.obj (op V), P.map i.op z = x ∧ P.map j.op z = y := by
  have := mono i
  have := mono j
  have ha {W : Etale S} (a : W ⟶ L) (b : W ⟶ D) (e : a ≫ i = b ≫ j) :
      P.map a.op x = P.map b.op y := by
    have hr : Set.range (base (a ≫ i)) ⊆ Set.range (base (u ≫ i)) := by
      rw [show Set.range (base (u ≫ i)) = Set.range (base i) ∩ Set.range (base j) from H.image]
      rintro _ ⟨w, rfl⟩
      exact ⟨⟨base a w, (base_apply _ _ _).symm⟩, ⟨base b w, by rw [e, base_apply]⟩⟩
    have : Imm (u ≫ i) := inferInstanceAs
      (PreAdicSpace.IsOpenImmersion ((adic u).hom ≫ (adic i).hom))
    obtain ⟨t, ht⟩ := factor (a ≫ i) hr
    have hu : t ≫ u = a := (cancel_mono i).mp (by rw [Category.assoc, ht])
    have hv : t ≫ v = b := (cancel_mono j).mp (by
      rw [Category.assoc, ← show u ≫ i = v ≫ j from over_ext H.comm, ht, e])
    rw [← hu, ← hv, op_comp, op_comp, P.map_comp, P.map_comp,
      types_comp_apply, types_comp_apply, he]
  let O : Bool → Etale S := fun b ↦ cond b L D
  let t : ∀ b, O b ⟶ V := Bool.rec j i
  let s : ∀ b, P.obj (op (O b)) := Bool.rec y x
  have hr : Sieve.ofArrows O t ∈ etaleSite S V := by
    apply Precoverage.generate_mem_toGrothendieck
    rw [Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff]
    intro p
    have hp : p ∈ Set.range (base i) ∪ Set.range (base j) := by rw [hc]; trivial
    exact hp.elim (fun a ↦ ⟨true, a⟩) (fun b ↦ ⟨false, b⟩)
  obtain ⟨z, hz, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp
    (h.isSheafFor _ hr) s (by
      rintro (_ | _) (_ | _) W a b e
      · rw [(cancel_mono j).mp e]
      · exact (ha b a e.symm).symm
      · exact ha a b e
      · rw [(cancel_mono i).mp e])
  exact ⟨z, hz true, hz false⟩

end ScottishEighteen.Affinoid.Site
end
