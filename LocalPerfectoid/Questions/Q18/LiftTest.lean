module

public import LocalPerfectoid.Questions.Q18.OnTests
public import LocalPerfectoid.Questions.Q18.DescendMap
public import LocalPerfectoid.Questions.Q18.Good
public import LocalPerfectoid.Questions.Q18.RefineTest
public import LocalPerfectoid.Questions.Q18.BaseModel

/-! # Finite local systems are represented by finite étale pairs -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]
    {L : AbSheaf (S := S)} {M : Type} [AddCommGroup M] [Finite M]
    {A B C D : Chart} {P : (Etale S)ᵒᵖ ⥤ Type}

variable {l : Hom (std S) A} {s : Hom A B} {t : Hom A C}
    {he : IsEtaleLocalDescription (morphism s ≫ morphism l)}
    {hg : IsEtaleLocalDescription (morphism t ≫ morphism l)}
    {z : P.obj (op (object hg))}

theorem good_works [IsStablyUniform D.R] (hl : PreAdicSpace.IsOpenImmersion (map l))
    (hs : s.IsFiniteEtale) (hq : Function.Surjective (map s).base) (ht : t.IsFiniteEtale)
    (hp : Presieve.IsSheaf (etaleSite S) P) (h : Above (object he) P z)
    {a : Hom A D} (ha : Good l (morphism a)) : Works (object ha.et) P z := by
  obtain ⟨E, i, j, hi, -, hu, sq⟩ := Chart.pull_full a s hs
  have := stable hi
  obtain ⟨W, p, q, _, hpq, -, sq'⟩ := Chart.pull_full i i hi
  have h₁ := ha.pull hs sq
  have h₂ := h₁.pull hs (sq'.paste_vert sq)
  let d : object h₁.et ⟶ object ha.et := over (morphism i) (Category.assoc _ _ _).symm
  let b : object h₁.et ⟶ object he := over (morphism j) (by
    change morphism j ≫ morphism s ≫ morphism l =
      (morphism i ≫ morphism a) ≫ morphism l
    rw [sq.w, Category.assoc])
  let r : object h₂.et ⟶ object h₁.et := over (morphism p) (Category.assoc _ _ _).symm
  let v : object h₂.et ⟶ object h₁.et := over (morphism q) (by
    change morphism q ≫ (morphism i ≫ morphism a) ≫ morphism l =
      (morphism p ≫ morphism i ≫ morphism a) ≫ morphism l
    rw [← Category.assoc, ← Category.assoc, ← sq'.w, Category.assoc (morphism p) (morphism i)])
  apply h.descend hp b d (hu hq) r v (ext sq'.w)
  intro g eg
  have hff := (Chart.finite_surjective hi).mp (hu hq)
  have : PreAdicSpace.IsOpenImmersion (morphism l).hom := hl
  have hg' : adic g ≫ morphism t = morphism i ≫ morphism a := by
    apply (cancel_mono (morphism l)).mp
    exact (Category.assoc (adic g) (morphism t) (morphism l)).trans (Over.w g.hom)
  obtain ⟨u, hu', hu''⟩ := descend_map hff hpq ht a (adic g) hg' (congrArg adic eg)
  let k : object ha.et ⟶ object hg := over u (by
    change u ≫ morphism t ≫ morphism l = morphism a ≫ morphism l
    rw [← Category.assoc, hu''])
  refine ⟨k, ext hu', fun m hm ↦ ext (ff_cancel hff ?_)⟩
  exact (congrArg adic hm).trans hu'.symm

theorem local_works (hl : PreAdicSpace.IsOpenImmersion (map l))
    (hs : s.IsFiniteEtale) (hq : Function.Surjective (map s).base) (ht : t.IsFiniteEtale)
    (hp : Presieve.IsSheaf (etaleSite S) P) (h : Above (object he) P z)
    (hl' : IsEtaleLocalDescription (morphism l)) : LocalWorks (object hl') P z := by
  intro Z u y
  have hy : Z.obj.hom.hom.base y ∈ Set.range (map l).base :=
    ⟨base u y, (PreAdicSpace.comp_base_apply _ _ _).symm.trans
      (congrArg (fun g ↦ g.hom.base y) (Over.w u.hom))⟩
  obtain ⟨V, F, D, v, f, q, i, k, hF, hD, hv, hf, hi, hk, hy', hq', he'⟩ := test_chart hl
    (etale Z) y hy
  have ha : Good l (morphism (i.comp q)) :=
    ⟨V, F, v, f, q, morphism i, hF, hv, hf, hi, hq', morphism_comp i q⟩
  let b : object ha.et ⟶ Z := over k (by
    change k ≫ Z.obj.hom = morphism (i.comp q) ≫ morphism l
    rw [he', morphism_comp, Category.assoc])
  exact ⟨_, b, hk, hy', good_works hl hs hq ht hp h ha⟩

theorem universal_of_above (hl : PreAdicSpace.IsOpenImmersion (map l))
    (hs : s.IsFiniteEtale) (hq : Function.Surjective (map s).base) (ht : t.IsFiniteEtale)
    (hp : Presieve.IsSheaf (etaleSite S) P) (h : Above (object he) P z)
    (hl' : IsEtaleLocalDescription (morphism l)) :
    Universal (over (morphism t) (show _ ≫ (object hl').obj.hom = (object hg).obj.hom from rfl))
      P z := by
  let b : object hg ⟶ object hl' := over (morphism t) rfl
  have hm : Mono (morphism l) := by
    have : PreAdicSpace.IsOpenImmersion (morphism l).hom := hl
    infer_instance
  intro Z a w
  obtain ⟨d, hd, hu⟩ := (local_works hl hs hq ht hp h hl').global hp a w
  have hd' : d ≫ b = a := by
    apply ext
    apply (cancel_mono (morphism l)).mp
    exact (Over.w (d ≫ b).hom).trans (Over.w a.hom).symm
  exact ⟨d, ⟨hd', hd⟩, fun k hk ↦ hu _ hk.2⟩

/-- Every finite local system on the full small étale site admits a
finite étale representing pair. Its universal section represents the
underlying set functor on all small étale objects. -/
theorem finite_representation (h : FiniteLocal L M) :
    Nonempty (Model (A := std S) (L.obj ⋙ forget _) (idEtale S)) := by
  apply rational_global (forget_sheaf L)
  intro p
  obtain ⟨A, B, D, l, s, t, V, he, hg, _, hl, -, hp, hs, hq, ht, z, hz⟩ := local_above h p
  have : PreAdicSpace.IsOpenImmersion (morphism l).hom := hl.immersion
  have hl' := IsEtaleLocalDescription.of_isOpenImmersion (morphism l) (IsAnalytic.ofPair _ _)
  exact ⟨A, l, V, hl', hl, hp, ⟨⟨D, t, ht, hg, z,
    universal_of_above hl.immersion hs hq ht (forget_sheaf L) hz hl'⟩⟩⟩

theorem represented (h : FiniteLocal L M) :
    ∃ (Y : Chart) (u : Hom (std S) Y) (hy : IsEtaleLocalDescription (morphism u)),
      u.IsFiniteEtale ∧ ∃ z : L.obj.obj (op (object hy)), ∀ Z : Etale S,
        Works Z (L.obj ⋙ forget _) (Y := object hy) z := by
  obtain ⟨⟨Y, u, hu, hy, z, hz⟩⟩ := finite_representation h
  have he : IsEtaleLocalDescription (morphism u) := by
    simpa only [Category.comp_id] using hy
  have e : object he = object hy := by
    congr 1
  let i := eqToIso e
  refine ⟨Y, u, he, hu, L.obj.map i.hom.op z, ?_⟩
  intro Z w
  let a : Z ⟶ object (idEtale S) := over Z.obj.hom (Category.comp_id _)
  let P : (Etale S)ᵒᵖ ⥤ Type := L.obj ⋙ forget _
  let π : object hy ⟶ object (idEtale S) := over (morphism u) rfl
  obtain ⟨b, ⟨-, hb⟩, hu'⟩ := hz a w
  refine ⟨b ≫ i.inv, ?_, ?_⟩
  · change P.map (b ≫ i.inv).op (P.map i.hom.op z) = w
    rw [← types_comp_apply, ← P.map_comp, ← op_comp, Category.assoc, Iso.inv_hom_id,
      Category.comp_id b]
    exact hb
  · intro t ht
    have hπ : (t ≫ i.hom) ≫ π = a := ext (by
      exact (Category.comp_id _).symm.trans (Over.w ((t ≫ i.hom) ≫ π).hom))
    have ht' : t ≫ i.hom = b := hu' _ ⟨hπ, by
      change P.map (t ≫ i.hom).op z = _
      rw [op_comp, P.map_comp, types_comp_apply]; exact ht⟩
    rw [← ht', Category.assoc, Iso.hom_inv_id, Category.comp_id]

end ScottishEighteen.Affinoid.Site
end
