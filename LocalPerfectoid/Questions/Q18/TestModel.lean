module

public import LocalPerfectoid.Questions.Q18.LocalModel
public import LocalPerfectoid.Questions.Q18.AffineLocal

/-! # Universal sections over finite étale tests in normal form -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A] {T : Pair A}
    (r : overBase T ⟶ overBase S) [PreAdicSpace.IsOpenImmersion r.hom]
    {P : (Etale S)ᵒᵖ ⥤ Type}

abbrev probe := (equivalence T).functor ⋙ tests r

instance : (tests r).Faithful where
  map_injective h := InducedCategory.hom_ext <| Over.OverMorphism.ext (congrArg adic h)

instance : (tests r).Full where
  map_surjective {X Y} f := by
    have : Mono r := by
      constructor
      intro Z a b e
      exact InducedCategory.hom_ext ((cancel_mono r.hom).mp (congrArg (fun j ↦ j.hom) e))
    have h : f.hom.left ≫ Y.obj.hom = X.obj.hom := by
      apply (cancel_mono r).mp
      exact (Category.assoc f.hom.left Y.obj.hom r).trans (Over.w f.hom)
    exact ⟨ObjectProperty.homMk (Over.homMk f.hom.left h), ext rfl⟩

theorem Universal.change {X Y Z W : Etale S} {f : X ⟶ Y} {g : Z ⟶ W}
    {x : P.obj (op X)} (h : Universal f P x) (e : Z ≅ X) (i : W ≅ Y)
    (he : e.hom ≫ f = g ≫ i.hom) :
    Universal g P (P.map e.hom.op x) := by
  intro U a u
  obtain ⟨b, ⟨hb, hb'⟩, -⟩ := h (a ≫ i.hom) u
  refine ⟨b ≫ e.inv, ⟨?_, ?_⟩, ?_⟩
  · rw [← cancel_mono i.hom, Category.assoc, ← he, Category.assoc, Iso.inv_hom_id_assoc, hb]
  · rw [← types_comp_apply, ← P.map_comp, ← op_comp, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, hb']
  · rintro k ⟨hk, hk'⟩
    rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply h.unique
    · rw [Category.assoc, he, ← Category.assoc, hk, hb]
    · rw [op_comp, P.map_comp, types_comp_apply, hk', hb']

theorem normalize {X Y : Covers T} (m : X ⟶ Y)
    {x : P.obj (op ((tests r).obj X))} (h : Universal ((tests r).map m) P x)
    (hs : Function.Surjective Y.obj.hom.hom.base) :
    ∃ (B C : CommAlgCat.FiniteEtale.{0} A) (u : B ⟶ C)
      (z : P.obj (op ((probe r).obj (op C)))),
      Function.Surjective (Affinoid.adic T B).hom.hom.base ∧ Universal
      ((probe r).map u.op) P z := by
  let E := equivalence T
  let e := E.counitIso.app X
  let i := E.counitIso.app Y
  let u := (E.inverse.map m).unop
  refine ⟨(E.inverse.obj Y).unop, (E.inverse.obj X).unop, u, _,
    ?_, h.change ((tests r).mapIso e) ((tests r).mapIso i) ?_⟩
  · intro a
    obtain ⟨b, rfl⟩ := hs a
    refine ⟨i.inv.hom.left.hom.base b, ?_⟩
    have ht : i.inv.hom.left ≫ (Affinoid.adic T (E.inverse.obj Y).unop).hom = Y.obj.hom :=
      Over.w i.inv.hom
    exact congrArg (fun j ↦ j.base b) (congrArg (fun j ↦ j.hom) ht)
  · exact (Functor.isoWhiskerRight E.counitIso (tests r)).hom.naturality m |>.symm

theorem normalize_pair {U : Chart} {s : Hom (std T) U}
    (hs : s.IsFiniteEtale) (hq : Function.Surjective (map s).base)
    (he : IsEtaleLocalDescription (morphism s ≫ r)) (M : Model P he) :
    ∃ (B C : CommAlgCat.FiniteEtale.{0} A) (u : B ⟶ C)
      (z : P.obj (op ((probe r).obj (op C)))),
      Function.Surjective (Affinoid.adic T B).hom.hom.base ∧ Universal
      ((probe r).map u.op) P z := by
  let Y : Covers T := ⟨Over.mk (morphism s), (covers_iff T _).mpr
    (isFiniteEtale_comapOfPair _ _ _ hs)⟩
  let X : Covers T := ⟨Over.mk (morphism M.s ≫ morphism s), (covers_iff T _).mpr (by
    change IsFiniteEtale (morphism M.s ≫ morphism s)
    rw [show morphism M.s ≫ morphism s = morphism (M.s.comp s) from
      InducedCategory.hom_ext (map_comp _ _).symm]
    exact isFiniteEtale_comapOfPair _ _ _ (M.fin.comp hs))⟩
  let m : X ⟶ Y := ObjectProperty.homMk (Over.homMk (morphism M.s) rfl)
  have ee : (object M.et) = (tests r).obj X := by
    change object (f := morphism M.s ≫ morphism s ≫ r) _ =
      object (f := (morphism M.s ≫ morphism s) ≫ r) _
    congr 1
  let e := eqToIso ee.symm
  have h : e.hom ≫ M.π he = (tests r).map m ≫ (Iso.refl _).hom := by
    rw [Iso.refl_hom, Category.comp_id]
    apply ext
    change adic e.hom ≫ morphism M.s = morphism M.s
    have hid : adic e.hom = 𝟙 M.Y.XSpace := by
      dsimp [e]
      simp [adic]
      exact eqToHom_refl M.Y.XSpace _
    rw [hid]; exact Category.id_comp _
  exact normalize r m (M.universal.change e (Iso.refl _) h) hq

theorem represents {B C : CommAlgCat.FiniteEtale.{0} A} {u : B ⟶ C}
    [Algebra B.obj C.obj] [IsScalarTower A B.obj C.obj]
    (hu : u.hom.hom.toRingHom = algebraMap B.obj C.obj)
    {x : P.obj (op ((probe r).obj (op C)))} (h : Universal ((probe r).map u.op) P x) :
    Effective.Represents (testAlgebras r P) B.obj (B := C.obj) x := by
  intro D _ _ _ _ _ _ y
  let W : CommAlgCat.FiniteEtale A := ⟨CommAlgCat.of A D, inferInstance, inferInstance⟩
  let l : B ⟶ W := ObjectProperty.homMk (CommAlgCat.ofHom (IsScalarTower.toAlgHom A B.obj D))
  obtain ⟨b, ⟨hb, hb'⟩, -⟩ := h ((probe r).map l.op) y
  let a := ((probe r).preimage b).unop
  have ha : u ≫ a = l := by
    apply Quiver.Hom.op_inj
    apply (probe r).map_injective
    rw [op_comp, Functor.map_comp, show (probe r).map a.op = b from Functor.map_preimage _ _, hb]
  let a' : C.obj →ₐ[B.obj] D := { a.hom.hom.toRingHom with
    commutes' := fun z ↦ by
      change a.hom.hom.toRingHom (algebraMap B.obj C.obj z) = _
      rw [← hu]
      exact congrArg (fun t ↦ t.hom.hom z) ha }
  let c (v : C.obj →ₐ[B.obj] D) : C ⟶ W :=
    ObjectProperty.homMk (CommAlgCat.ofHom (v.restrictScalars A))
  have hc (v : C.obj →ₐ[B.obj] D) : u ≫ c v = l := by
    apply InducedCategory.hom_ext
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro z
    change v (u.hom.hom.toRingHom z) = algebraMap B.obj D z
    rw [hu, v.commutes]
  refine ⟨a', ?_, ?_⟩
  · change P.map ((probe r).map a.op).op x = y
    rw [show (probe r).map a.op = b from Functor.map_preimage _ _]
    exact hb'
  · intro v hv
    have he : (probe r).map (c v).op = b :=
      h.unique (by rw [← Functor.map_comp, ← op_comp, hc, hb]) (hv.trans hb'.symm)
    have he' : c v = a := Quiver.Hom.op_inj ((probe r).map_injective (he.trans
      (show (probe r).map a.op = b from Functor.map_preimage _ _).symm))
    exact AlgHom.ext fun z ↦ congrArg (fun k ↦ k.hom.hom z) he'

end ScottishEighteen.Affinoid.Site
end
