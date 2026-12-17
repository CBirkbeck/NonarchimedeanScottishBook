module

public import LocalPerfectoid.Questions.Q18.SiteModel

/-! # Representability is local on the base -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open CategoryTheory.Limits

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {T U V W Z : Etale S} {P : (Etale S)ᵒᵖ ⥤ Type}

theorem inc_hom (Z : Etale S) (O : Opens (space Z).obj) :
    (adic (inc Z O)).hom = (space Z).obj.ofRestrict O.isOpenEmbedding :=
  ofRestrict_hom _ _

instance inc_imm (Z : Etale S) (O : Opens (space Z).obj) :
    PreAdicSpace.IsOpenImmersion (adic (inc Z O)).hom := by
  rw [inc_hom]
  infer_instance

theorem glue_maps {I : Type} (O : I → Opens (space Z).obj) (hc : ⨆ i, O i = ⊤)
    (b : ∀ i, sub Z (O i) ⟶ V)
    (he : ∀ i j {A : Etale S} (f : A ⟶ sub Z (O i)) (g : A ⟶ sub Z (O j)),
      f ≫ inc Z (O i) = g ≫ inc Z (O j) → f ≫ b i = g ≫ b j) :
    ∃ k : Z ⟶ V, ∀ i, inc Z (O i) ≫ k = b i := by
  let a i := (space Z).obj.ofRestrict (O i).isOpenEmbedding
  let d i := (adic (b i)).hom
  have h (i j : I) : pullback.fst (a i) (a j) ≫ d i = pullback.snd _ _ ≫ d j := by
    let X : AdicSpace.{0} := ⟨pullback (a i) (a j),
      PreAdicSpace.isAdic_of_isOpenImmersion (space (sub Z (O i))).property
        (pullback.fst (a i) (a j))⟩
    let p : X ⟶ space (sub Z (O i)) := ObjectProperty.homMk (pullback.fst (a i) (a j))
    let q : X ⟶ space (sub Z (O j)) := ObjectProperty.homMk (pullback.snd (a i) (a j))
    have heq : p ≫ adic (inc Z (O i)) = q ≫ adic (inc Z (O j)) :=
      InducedCategory.hom_ext (by
        change p.hom ≫ (adic (inc Z (O i))).hom = q.hom ≫ (adic (inc Z (O j))).hom
        rw [inc_hom, inc_hom]; exact pullback.condition (f := a i) (g := a j))
    have : PreAdicSpace.IsOpenImmersion p.hom := inferInstanceAs
      (PreAdicSpace.IsOpenImmersion (pullback.fst (a i) (a j)))
    let A := object ((etale (sub Z (O i))).isOpenImmersion_comp p)
    let f : A ⟶ sub Z (O i) := over p rfl
    let g : A ⟶ sub Z (O j) := over q (by
      change q ≫ adic (inc Z (O j)) ≫ Z.obj.hom = p ≫ adic (inc Z (O i)) ≫ Z.obj.hom
      rw [← Category.assoc, ← heq, Category.assoc])
    exact congrArg (fun t ↦ (adic t).hom) (he i j f g (ext heq))
  let k := PreAdicSpace.glueMorphisms (space Z).property.isSheafy O hc d h
  have hk i : a i ≫ k = d i :=
    PreAdicSpace.ofRestrict_glueMorphisms (space Z).property.isSheafy O hc d h i
  have hl : (ObjectProperty.homMk k : space Z ⟶ space V) ≫ V.obj.hom = Z.obj.hom := by
    apply InducedCategory.hom_ext
    apply PreAdicSpace.hom_ext_of_ofRestrict (space Z).property.isSheafy O hc
    intro i
    change a i ≫ k ≫ V.obj.hom.hom = a i ≫ Z.obj.hom.hom
    rw [← Category.assoc, hk]
    rw [show a i = (adic (inc Z (O i))).hom from (inc_hom _ _).symm]
    exact congrArg (fun l ↦ l.hom) (Over.w (b i).hom)
  refine ⟨over (ObjectProperty.homMk k) hl, fun i ↦ over_ext ?_⟩
  change (adic (inc Z (O i))).hom ≫ k = d i
  rw [inc_hom]
  exact hk i

variable {f : V ⟶ T} {x : P.obj (op V)}

def On (f : V ⟶ T) (P : (Etale S)ᵒᵖ ⥤ Type) (x : P.obj (op V))
    (O : Set (space T).obj) : Prop :=
  ∀ ⦃Z : Etale S⦄ (a : Z ⟶ T), Set.range (base a) ⊆ O →
    ∀ z : P.obj (op Z), ∃! b : Z ⟶ V, b ≫ f = a ∧ P.map b.op x = z

theorem on_range {l : U ⟶ T} {i : W ⟶ V} [Imm l] [Imm i]
    {g : W ⟶ U} (he : i ≫ f = g ≫ l) (hi : Set.range (base i) = base f ⁻¹' Set.range (base l))
    (h : Universal g P (P.map i.op x)) : On f P x (Set.range (base l)) := by
  intro Z a ha z
  obtain ⟨k, hk⟩ := factor a ha
  obtain ⟨v, ⟨hv, hv'⟩, hu⟩ := h k z
  refine ⟨v ≫ i, ⟨by rw [Category.assoc, he, ← Category.assoc, hv, hk],
    by rw [op_comp, P.map_comp, types_comp_apply, hv']⟩, ?_⟩
  rintro b ⟨hb, hb'⟩
  have hr : Set.range (base b) ⊆ Set.range (base i) := by
    rw [hi]
    rintro _ ⟨p, rfl⟩
    rw [Set.mem_preimage, ← base_apply, hb]
    exact ha (Set.mem_range_self _)
  obtain ⟨t, ht⟩ := factor b hr
  have := mono l
  have ht' : t ≫ g = k := (cancel_mono l).mp (by
    rw [Category.assoc, ← he, ← Category.assoc, ht, hb, hk])
  rw [← ht, op_comp, P.map_comp, types_comp_apply] at hb'
  exact ht.symm.trans (congrArg (· ≫ i) (hu t ⟨ht', hb'⟩))

def LocallyUniversal (f : V ⟶ T) (P : (Etale S)ᵒᵖ ⥤ Type) (x : P.obj (op V)) :=
  ∀ p : (space T).obj, ∃ O : Opens (space T).obj, p ∈ O ∧ On f P x O

theorem neighbourhood (h : LocallyUniversal f P x) (a : Z ⟶ T) (z : (space Z).obj) :
    ∃ O : Opens (space Z).obj, z ∈ O ∧ ∃ U : Set (space T).obj,
      Set.range (base (inc Z O ≫ a)) ⊆ U ∧ On f P x U := by
  obtain ⟨U, hu, hU⟩ := h (base a z)
  let O : Opens (space Z).obj := ⟨base a ⁻¹' U, U.isOpen.preimage (base a).hom.continuous⟩
  refine ⟨O, hu, U, ?_, hU⟩
  rintro _ ⟨y, rfl⟩
  rw [base_apply]
  have h' : base (inc Z O) y ∈ Set.range (base (inc Z O)) := Set.mem_range_self _
  rw [range_inc] at h'
  exact h'

theorem LocallyUniversal.unique (h : LocallyUniversal f P x) {a b : Z ⟶ V}
    (e : a ≫ f = b ≫ f) (he : P.map a.op x = P.map b.op x) : a = b := by
  apply over_ext
  apply PreAdicSpace.hom_ext_of_forall_exists_isOpenImmersion (space Z).property.isSheafy
  intro z
  obtain ⟨O, hz, U, hs, hU⟩ := neighbourhood h (a ≫ f) z
  have ht : inc Z O ≫ a = inc Z O ≫ b := (hU _ hs _).unique
    ⟨Category.assoc _ _ _, by rw [op_comp, P.map_comp, types_comp_apply, he]⟩
    ⟨by rw [Category.assoc, e], by rw [op_comp, P.map_comp, types_comp_apply]⟩
  refine ⟨_, (adic (inc Z O)).hom, inc_imm Z O, ?_, congrArg (fun d ↦ (adic d).hom) ht⟩
  change z ∈ Set.range (base (inc Z O))
  rw [range_inc]; exact hz

theorem LocallyUniversal.global (h : LocallyUniversal f P x)
    (hp : Presieve.IsSheaf (etaleSite S) P) :
    Universal f P x := by
  intro Z a z
  choose O ho U hu hU using neighbourhood h a
  have hc : ⨆ p, O p = ⊤ := eq_top_iff.mpr fun p _ ↦ Opens.mem_iSup.mpr ⟨p, ho p⟩
  let i p := inc Z (O p)
  choose b hb hb' using fun p ↦ (hU p _ (hu p) (P.map (i p).op z)).exists
  obtain ⟨k, hk⟩ := glue_maps O hc b (by
    intro p q D t u e
    apply h.unique
    · rw [Category.assoc, Category.assoc, hb, hb, ← Category.assoc, ← Category.assoc, e]
    · rw [op_comp, op_comp, P.map_comp, P.map_comp, types_comp_apply, types_comp_apply, hb', hb']
      change P.map t.op (P.map (inc Z (O p)).op z) = P.map u.op (P.map (inc Z (O q)).op z)
      rw [← types_comp_apply, ← P.map_comp, ← op_comp, ← types_comp_apply, ← P.map_comp, ← op_comp,
        e])
  have he : k ≫ f = a := by
    apply over_ext
    apply PreAdicSpace.hom_ext_of_ofRestrict (space Z).property.isSheafy O hc
    intro p
    rw [← inc_hom]
    exact congrArg (fun t ↦ (adic t).hom)
      (show inc Z (O p) ≫ k ≫ f = inc Z (O p) ≫ a by rw [← Category.assoc, hk, hb])
  have hz : P.map k.op x = z := by
    have hr : Sieve.ofArrows (fun p ↦ sub Z (O p)) i ∈ etaleSite S Z := by
      apply Precoverage.generate_mem_toGrothendieck
      rw [Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff]
      intro p
      exact ⟨p, show p ∈ Set.range (base (inc Z (O p))) by rw [range_inc]; exact ho p⟩
    refine (hp.isSheafFor _ hr).isSeparatedFor.ext ?_
    rintro _ _ ⟨p⟩
    change P.map (inc Z (O p)).op (P.map k.op x) = _
    rw [← types_comp_apply, ← P.map_comp, ← op_comp, hk]
    exact hb' p
  exact ⟨k, ⟨he, hz⟩, fun b hb ↦ h.unique (hb.1.trans he.symm) (hb.2.trans hz.symm)⟩

end ScottishEighteen.Affinoid.Site
end
