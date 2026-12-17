module

public import LocalPerfectoid.Questions.Q18.Sheets
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Finite constant covers classify locally constant functions -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch.Chart

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.AdicSpace
open CategoryTheory CategoryTheory.Limits TopologicalSpace

variable {M : Type} {X Y Z : PreAdicSpace.{0}}

structure Sheets (s : Y ⟶ X) (M : Type) where
  i : M → (X ⟶ Y)
  [imm : ∀ m, PreAdicSpace.IsOpenImmersion (i m)]
  ret : ∀ m, i m ≫ s = 𝟙 X
  fibre : ∀ y : Y, ∃! m, y ∈ Set.range (i m).base

namespace Sheets

attribute [instance] imm

variable {s : Y ⟶ X} (H : Sheets s M)

def label : LocallyConstant Y M where
  toFun y := (H.fibre y).exists.choose
  isLocallyConstant := IsLocallyConstant.iff_isOpen_fiber.mpr fun m ↦ by
    convert (H.i m).isOpenEmbedding.isOpen_range using 1
    ext y
    exact ⟨fun e ↦ (show _ = m from e) ▸ (H.fibre y).exists.choose_spec,
      fun hy ↦ (H.fibre y).unique (H.fibre y).exists.choose_spec hy⟩

theorem label_eq (y : Y) (m : M) : H.label y = m ↔ y ∈ Set.range (H.i m).base :=
  ⟨fun e ↦ e ▸ (H.fibre y).exists.choose_spec,
    fun hy ↦ (H.fibre y).unique (H.fibre y).exists.choose_spec hy⟩

theorem local_eq (v : Z ⟶ Y) (m : M) (h : ∀ z, H.label (v.base z) = m) :
    v = v ≫ s ≫ H.i m := by
  have hr : Set.range v.base ⊆ Set.range (H.i m).base := by
    rintro _ ⟨z, rfl⟩
    exact (H.label_eq _ m).mp (h z)
  let a := PreAdicSpace.IsOpenImmersion.lift (H.i m) v hr
  have ha : a ≫ H.i m = v := PreAdicSpace.IsOpenImmersion.lift_fac _ _ _
  rw [← ha, Category.assoc, ← Category.assoc (H.i m), H.ret, Category.id_comp]

theorem universal (hZ : PreAdicSpace.isSheafy Z) (f : Z ⟶ X) (u : LocallyConstant Z M) :
    ∃! g : Z ⟶ Y, g ≫ s = f ∧ ∀ z, H.label (g.base z) = u z := by
  let U : M → Opens Z := fun m ↦ ⟨{z | u z = m}, u.isLocallyConstant.isOpen_fiber m⟩
  have hc : ⨆ m, U m = ⊤ := eq_top_iff.mpr fun z _ ↦ Opens.mem_iSup.mpr ⟨u z, rfl⟩
  let a (m : M) := Z.ofRestrict (U m).isOpenEmbedding
  let v (m : M) := a m ≫ f ≫ H.i m
  have h (m n : M) : pullback.fst (a m) (a n) ≫ v m = pullback.snd _ _ ≫ v n := by
    by_cases he : m = n
    · subst n
      rw [show pullback.fst (a m) (a m) = pullback.snd _ _ from
        (cancel_mono (a m)).mp pullback.condition]
    apply PreAdicSpace.hom_ext_of_forall_exists_isOpenImmersion
      (PreAdicSpace.isSheafy_of_isOpenImmersion hZ (pullback.fst _ _ ≫ a m))
    intro p
    exfalso
    have eq : (a m).base ((pullback.fst (a m) (a n)).base p) =
        (a n).base ((pullback.snd (a m) (a n)).base p) := by
      rw [← PreAdicSpace.comp_base_apply, ← PreAdicSpace.comp_base_apply, pullback.condition]
    have hm : u ((a m).base ((pullback.fst (a m) (a n)).base p)) = m :=
      ((pullback.fst (a m) (a n)).base p).property
    have hn : u ((a n).base ((pullback.snd (a m) (a n)).base p)) = n :=
      ((pullback.snd (a m) (a n)).base p).property
    exact he (hm.symm.trans ((congrArg u eq).trans hn))
  let g := PreAdicSpace.glueMorphisms hZ U hc v h
  have hg (m : M) : a m ≫ g = v m := PreAdicSpace.ofRestrict_glueMorphisms hZ U hc v h m
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · apply PreAdicSpace.hom_ext_of_ofRestrict hZ U hc
    intro m
    change a m ≫ g ≫ s = a m ≫ f
    rw [← Category.assoc, hg]
    simp only [v, Category.assoc, H.ret, Category.comp_id]
  · intro z
    let t : Z.restrict (U (u z)).isOpenEmbedding := ⟨z, rfl⟩
    have e : (a (u z)).base t = z := rfl
    apply (H.label_eq _ _).mpr
    refine ⟨f.base z, ?_⟩
    have hh := congrArg (fun j ↦ j.base t) (hg (u z))
    simpa only [v, PreAdicSpace.comp_base_apply, e] using hh.symm
  · rintro g' ⟨h₁, h₂⟩
    apply PreAdicSpace.hom_ext_of_ofRestrict hZ U hc
    intro m
    change a m ≫ g' = a m ≫ g
    rw [hg]
    refine (H.local_eq (a m ≫ g') m ?_).trans ?_
    · intro z
      rw [PreAdicSpace.comp_base_apply, h₂]
      exact z.property
    · rw [Category.assoc, ← Category.assoc g', h₁]

end Sheets

theorem discrete (A : Chart) [IsStablyUniform A.R] (M : Type) [Finite M] :
    ∃ (Y : Chart) (s : Hom A Y) (u : LocallyConstant Y.X M),
      s.IsFiniteEtale ∧ Nonempty (Sheets (map s) M) ∧
      ∀ (Z : AdicSpace.{0}) (f : Z ⟶ A.XSpace) (v : LocallyConstant Z.obj M),
        ∃! g : Z ⟶ Y.XSpace, g ≫ morphism s = f ∧ ∀ z, u (g.hom.base z) = v z := by
  obtain ⟨Y, s, i, hs, hi, hret, hcover⟩ := sheets A M
  let H : Sheets (map s) M := { i := fun m ↦ map (i m), imm := hi, ret := hret, fibre := hcover }
  refine ⟨Y, s, H.label, hs, ⟨H⟩, ?_⟩
  intro Z f v
  obtain ⟨g, ⟨h₁, h₂⟩, hg⟩ := H.universal Z.property.isSheafy f.hom v
  refine ⟨ObjectProperty.homMk g, ⟨InducedCategory.hom_ext h₁, h₂⟩, ?_⟩
  rintro k ⟨hk, hk'⟩
  exact InducedCategory.hom_ext (hg k.hom ⟨congrArg (fun l ↦ l.hom) hk, hk'⟩)

end ScottishEighteen.Patch.Chart
end
