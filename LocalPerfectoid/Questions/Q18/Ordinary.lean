module

public import LocalPerfectoid.Questions.Q18.TreeStep

/-! # Local systems trivial on ordinary opens are represented -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open ScottishNine.LaurentTree

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {A B C D : Chart} {f : A.XSpace ⟶ overBase S}
    (hf : IsEtaleLocalDescription f) {P : (Etale S)ᵒᵖ ⥤ Type}

def Has (P : (Etale S)ᵒᵖ ⥤ Type) (U : Set A.Val) : Prop :=
  ∀ (B : Chart) [IsStablyUniform B.R] (t : Hom A B) (h : Open t U),
    Nonempty (Model P (restrict hf t h.immersion))

theorem model_eq {f g : B.XSpace ⟶ overBase S}
    {hf : IsEtaleLocalDescription f} {hg : IsEtaleLocalDescription g} (h : f = g) :
    Model P hf = Model P hg := by cases h; rfl

theorem cuts (hp : Presieve.IsSheaf (etaleSite S) P) (Q : PairOfDefinition A.R) :
    Cuts A.pair.plus (fun p : Q.Presentation ↦ Has hf P (domain A.pair.plus p)) := by
  intro p c a b h _ hb hl hr _ B _ t ht
  obtain ⟨z, hz, hz'⟩ := Chart.pull_branch ht hb a
  obtain ⟨C, D, E, _, _, l, r, p', q, H⟩ := Chart.laurent B z
  rw [← hz, ← hz'] at H
  let V := domain A.pair.plus (branch p c a b)
  let W := domain A.pair.plus (branch p c b a)
  have hV : V ∈ spaRationalFamily A.pair.plus := Chart.rat_domain (admissible_branch h ..)
  have hW : W ∈ spaRationalFamily A.pair.plus := Chart.rat_domain (admissible_branch h ..)
  have h₀ : V ∪ W = domain A.pair.plus p := by
    obtain ⟨h₁, h₂, -⟩ := domains A.pair.plus hb a
    unfold V W
    rw [h₁, h₂]
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, ← and_or_left, le_total, and_true]
  have h₁ := t.spaComap_preimage_mem_spaRationalFamily_of_isTateRing hV
  have h₂ := t.spaComap_preimage_mem_spaRationalFamily_of_isTateRing hW
  have hu := Chart.open_of_represents (f := l) H.left h₁
  have hv := Chart.open_of_represents (f := r) H.right h₂
  have hcov : t.spaComap ⁻¹' V ∪ t.spaComap ⁻¹' W = Set.univ := by
    rw [← Set.preimage_union, h₀]
    exact Set.eq_univ_of_forall ht.images
  obtain ⟨M⟩ := hl C (l.comp t) (ht.comp hu (Set.subset_union_left.trans h₀.le))
  obtain ⟨N⟩ := hr D (r.comp t) (ht.comp hv (Set.subset_union_right.trans h₀.le))
  have e (D : Chart) (r : Hom B D) :
      morphism (r.comp t) ≫ f = morphism r ≫ morphism t ≫ f := by
    rw [← Category.assoc]
    exact congrArg (· ≫ f) (InducedCategory.hom_ext (map_comp r t))
  apply step (restrict hf t ht.immersion) hp hu hv h₁ h₂ hcov H
  · exact (show Nonempty (Model P (restrict (restrict hf t ht.immersion) l hu.immersion)) by
      convert (show Nonempty (Model P (restrict hf (l.comp t)
        (ht.comp hu (Set.subset_union_left.trans h₀.le)).immersion)) from ⟨M⟩) using 1
      exact model_eq (e _ _).symm).some
  · exact (show Nonempty (Model P (restrict (restrict hf t ht.immersion) r hv.immersion)) by
      convert (show Nonempty (Model P (restrict hf (r.comp t)
        (ht.comp hv (Set.subset_union_right.trans h₀.le)).immersion)) from ⟨N⟩) using 1
      exact model_eq (e _ _).symm).some

theorem empty_section (hp : Presieve.IsSheaf (etaleSite S) P)
    (T : Etale S) [IsEmpty (space T).obj] : ∃! _z : P.obj (op T), True := by
  let a : Empty → Etale S := fun x ↦ x.elim
  let b : ∀ x, a x ⟶ T := fun x ↦ x.elim
  have hc : Sieve.ofArrows a b ∈ etaleSite S T := by
    apply Precoverage.generate_mem_toGrothendieck
    rw [Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff]
    exact fun p ↦ isEmptyElim (show (space T).obj from p)
  obtain ⟨z, hz, hu⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp (hp.isSheafFor _ hc)
    (fun x ↦ x.elim) (fun x ↦ x.elim)
  exact ⟨z, True.intro, fun y _ ↦ hu y (fun x ↦ x.elim)⟩

theorem empty_model (hp : Presieve.IsSheaf (etaleSite S) P) [IsEmpty A.X] :
    Nonempty (Model P hf) := by
  let s := Pair.Hom.id A.pair
  have hi : PreAdicSpace.IsOpenImmersion (map (A := A) (B := A) s) := by
    unfold s
    rw [Chart.map_id]; infer_instance
  let he := restrict hf s hi
  have : IsEmpty (space (object he)).obj := inferInstanceAs (IsEmpty A.X)
  obtain ⟨x, -, -⟩ := empty_section hp (object he)
  refine ⟨⟨A, s, Pair.Hom.isFiniteEtale_id _, he, x, ?_⟩⟩
  intro Z t z
  have : IsEmpty (space Z).obj := Function.isEmpty (show (space Z).obj → A.X from base t)
  have e : morphism (S := A) (T := A) s = 𝟙 A.XSpace := InducedCategory.hom_ext (Chart.map_id A)
  let j : Z ⟶ object he := over (show space Z ⟶ space (object he) from t.hom.left) (by
    change adic t ≫ morphism (S := A) (T := A) s ≫ f = _
    rw [e]
    exact (congrArg (adic t ≫ ·) (Category.id_comp f)).trans (Over.w t.hom))
  refine ⟨j, ⟨ext ?_, (empty_section hp Z).unique True.intro True.intro⟩, ?_⟩
  · change adic t ≫ morphism (S := A) (T := A) s = adic t
    rw [e]; exact Category.comp_id (adic t)
  · intro k hk
    apply over_ext
    exact PreAdicSpace.hom_ext_of_forall_exists_isOpenImmersion (space Z).property.isSheafy
      (fun z ↦ isEmptyElim (show (space Z).obj from z))

theorem global [IsStablyUniform A.R] (hp : Presieve.IsSheaf (etaleSite S) P)
    (hleaf : ∀ a : A.Val, ∃ V : Set A.Val, IsOpen V ∧ a ∈ V ∧
      ∀ W ∈ spaRationalFamily A.pair.plus, W ⊆ V → Has hf P W) :
    Nonempty (Model P hf) := by
  rcases isEmpty_or_nonempty A.Val with hem | hne
  · have : IsEmpty A.X := Function.isEmpty A.point
    exact empty_model hf hp
  choose V ho hm hl using hleaf
  have hc : ⋃ i, V i = Set.univ := Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨x, hm x⟩
  obtain ⟨Q, -⟩ := A.sheaf.exists_compatible_isSheaf
  have H := ScottishNine.LaurentTree.global (P := Q) A.pair.plus V ho hc _
    (cuts hf hp Q) (fun q hq i hs ↦ hl i _ (Chart.rat_domain hq) hs)
  change Has hf P (domain A.pair.plus (PairOfDefinition.Presentation.trivial Q)) at H
  rw [domain_trivial] at H
  have hid : Open (A := A) (B := A) (Pair.Hom.id A.pair) Set.univ := by
    constructor
    · rw [Chart.map_id]; infer_instance
    · rw [Chart.map_id, Chart.id_range, Set.preimage_univ]
  convert H A (Pair.Hom.id A.pair) hid using 1
  exact model_eq (show morphism (S := A) (T := A) (Pair.Hom.id A.pair) ≫ f = f by
    rw [show morphism (S := A) (T := A) (Pair.Hom.id A.pair) = 𝟙 _ from
      InducedCategory.hom_ext (Chart.map_id A), Category.id_comp]).symm

variable {L : AbSheaf (S := S)} {M : Type} [AddCommGroup M]

def Ordinary (L : AbSheaf (S := S)) (M : Type) [AddCommGroup M] (T : Etale S) : Prop :=
  ∀ p : (space T).obj, ∃ (Y : Etale S) (i : Y ⟶ T), Imm i ∧
    p ∈ Set.range (base i) ∧ Nonempty (Trivialization L Y M)

theorem forget_sheaf (L : AbSheaf (S := S)) :
    Presieve.IsSheaf (etaleSite S) (L.obj ⋙ forget _) :=
  Presieve.isSheaf_iso _ (Functor.isoWhiskerLeft L.obj (forget _).coreprW)
    (L.property (forget _).coreprX)

/-- A finite local system trivial on ordinary opens of a stably uniform
affinoid étale over the base is represented there on every small étale test. -/
theorem ordinary [IsStablyUniform A.R] [Finite M] (h : Ordinary L M (object hf)) :
    Nonempty (Model (L.obj ⋙ forget _) hf) := by
  apply global hf (forget_sheaf L)
  intro a
  obtain ⟨Y, i, hi, ha, ⟨e⟩⟩ := h (A.point.symm a)
  refine ⟨A.point.symm ⁻¹' Set.range (base i),
    hi.base_open.isOpen_range.preimage A.point.symm.continuous, ha, ?_⟩
  intro W _ hW B _ l hl
  let b := arrow (restrict hf l hl.immersion) hf l rfl
  have hr : Set.range (base b) ⊆ Set.range (base i) := by
    change Set.range (map l).base ⊆ _
    rw [hl.image]
    intro p hp
    have hx : A.point.symm (A.point p) ∈ Set.range (base i) := hW hp
    rwa [Homeomorph.symm_apply_apply] at hx
  obtain ⟨k, -⟩ := factor b hr
  exact trivial _ (e.pull k)

end ScottishEighteen.Affinoid.Site
end
