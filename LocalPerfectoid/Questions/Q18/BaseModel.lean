module

public import LocalPerfectoid.Questions.Q18.LocalAbove
public import LocalPerfectoid.Questions.Q18.Good

/-! # Base change of representing models and passage to a global model -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {L : AbSheaf (S := S)} {M : Type} [AddCommGroup M] [Finite M]
    {A B C D : Chart} {P : (Etale S)ᵒᵖ ⥤ Type}

theorem Universal.pullback {X Y Z T : Etale S} {x : P.obj (op Y)}
    {f : Y ⟶ X} {g : Z ⟶ X} {p : T ⟶ Z} {q : T ⟶ Y}
    (h : Universal f P x) (sq : IsPullback (adic p) (adic q) (adic g) (adic f)) :
    Universal p P (P.map q.op x) := by
  intro W a w
  obtain ⟨b, ⟨hb, hb'⟩, hu⟩ := h (a ≫ g) w
  have he : adic a ≫ adic g = adic b ≫ adic f := congrArg adic hb.symm
  let u := sq.lift (adic a) (adic b) he
  have h₁ : u ≫ adic p = adic a := sq.lift_fst _ _ _
  have h₂ : u ≫ adic q = adic b := sq.lift_snd _ _ _
  have hl : u ≫ T.obj.hom = W.obj.hom := by
    rw [← Over.w p.hom, ← Category.assoc, show p.hom.left = adic p from rfl, h₁]
    exact Over.w a.hom
  let d : W ⟶ T := over u hl
  have hd : d ≫ q = b := ext h₂
  refine ⟨d, ⟨ext h₁, by rw [← types_comp_apply, ← P.map_comp, ← op_comp, hd, hb']⟩, ?_⟩
  rintro l ⟨hl, hl'⟩
  have hq : l ≫ q = b := hu _ ⟨by
    rw [Category.assoc, show q ≫ f = p ≫ g from ext sq.w.symm, ← Category.assoc, hl],
    by rw [op_comp, P.map_comp, types_comp_apply, hl']⟩
  exact ext (sq.hom_ext ((congrArg adic hl).trans h₁.symm) ((congrArg adic hq).trans h₂.symm))

theorem Model.changeBase [IsStablyUniform B.R] {f : A.XSpace ⟶ overBase S}
    {g : B.XSpace ⟶ overBase S} (hf : IsEtaleLocalDescription f)
    (hg : IsEtaleLocalDescription g) (M : Model P hf) (a : Hom A B)
    (ha : PreAdicSpace.IsOpenImmersion (map a)) (ha' : morphism a ≫ f = g) :
    Nonempty (Model P hg) := by
  obtain ⟨W, p, q, hp, sq⟩ := Chart.pull a M.s M.fin
  have : PreAdicSpace.IsOpenImmersion (morphism a).hom := ha
  have : PreAdicSpace.IsOpenImmersion (morphism q).hom := pull_open sq
  have he : morphism q ≫ morphism M.s ≫ f = morphism p ≫ g := by
    rw [← Category.assoc, ← sq.w, Category.assoc, ha']
  have et : IsEtaleLocalDescription (morphism p ≫ g) :=
    he ▸ M.et.isOpenImmersion_comp (morphism q)
  let i := arrow hg hf a ha'
  let j := arrow et M.et q he
  let k := arrow et hg p rfl
  exact ⟨⟨W, p, hp, et, P.map j.op M.x,
    M.universal.pullback (q := j) (p := k) (g := i) sq⟩⟩

variable [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]

abbrev idEtale (S : Pair R) : IsEtaleLocalDescription (𝟙 (overBase S)) :=
  IsEtaleLocalDescription.id (IsAnalytic.ofPair _ _)

theorem rational_global
    (hp : Presieve.IsSheaf (etaleSite S) P)
    (h : ∀ p : (overBase S).obj, ∃ (A : Chart) (l : Hom (std S) A) (V : Set (std S).Val)
      (he : IsEtaleLocalDescription (morphism l)),
      Open l V ∧ p ∈ Set.range (map l).base ∧ Nonempty (Model P he)) :
    Nonempty (Model (A := std S) P (idEtale S)) := by
  apply global (idEtale S) hp
  intro x
  obtain ⟨A, l, V, he, hl, hm, ⟨M⟩⟩ := h ((std S).point.symm x)
  rw [hl.image, Set.mem_preimage, Homeomorph.apply_symm_apply] at hm
  have ho : IsOpen V := by
    have hi := hl.immersion.base_open.isOpen_range
    rw [hl.image] at hi
    exact (std S).point.isQuotientMap.isOpen_preimage.mp hi
  refine ⟨V, ho, hm, ?_⟩
  intro W _ hw B _ r hr
  obtain ⟨a, ha, ha'⟩ := hl.relative hr hw
  apply M.changeBase he (restrict (idEtale S) r hr.immersion) a ha'.immersion
  rw [← morphism_comp, ha, Category.comp_id]

end ScottishEighteen.Affinoid.Site
end
