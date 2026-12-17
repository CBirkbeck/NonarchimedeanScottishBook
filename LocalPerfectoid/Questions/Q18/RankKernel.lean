module
public import LocalPerfectoid.Questions.Q18.NormalEpi

/-! # The kernel of a categorical reduction over every source trivialization -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open Frames

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {U V W X Y Z : Etale S} {P : (Etale S)ᵒᵖ ⥤ Type}

open CategoryTheory.Limits
variable {L K : AbSheaf (S := S)} {p n d : ℕ} [Fact p.Prime] {f : L ⟶ K}

omit [Fact p.Prime] in
theorem IsReductionQuotient.annihilator (hq : IsReductionQuotient f p n) :
    (p ^ (n + 1) • 𝟙 K) = 0 := by
  have : Epi f := Cofork.IsColimit.epi hq.choose_spec.some
  apply (cancel_epi f).mp
  have hz := hq.choose
  rw [Preadditive.nsmul_comp, Category.id_comp] at hz
  rw [Preadditive.comp_nsmul, Category.comp_id, comp_zero, hz]

omit [Fact p.Prime] in
theorem IsReductionQuotient.torsion (h : (p ^ ((n + 1) + 1) • 𝟙 L) = 0)
    (hq : IsReductionQuotient f p n) (w : Sections L U)
    (hw : f.hom.app (op U) w = 0) : p • w = 0 := by
  obtain ⟨hπ, ⟨hc⟩⟩ := hq
  have hzero : (p ^ (n + 1) • 𝟙 L) ≫ (p • 𝟙 L) = 0 := by
    rw [Preadditive.comp_nsmul, Category.comp_id, ← mul_smul, mul_comm, ← pow_succ]
    exact h
  let g : K ⟶ L := hc.desc (CokernelCofork.ofπ _ hzero)
  have hg : f ≫ g = p • 𝟙 L := Cofork.IsColimit.π_desc hc
  rw [← multiple_app, ← hg]
  change g.hom.app (op U) (f.hom.app (op U) w) = _
  rw [hw, map_zero]

theorem mod_eq_of_torsion (x : ZMod (p ^ ((n + 1) + 1))) (h : p • x = 0) :
    modMap p n x = 0 := by
  have ht : ((p * x.val : ℕ) : ZMod (p ^ ((n + 1) + 1))) = 0 := by
    rwa [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp ht
  have hd' : p * p ^ (n + 1) ∣ p * x.val := (congrArg (fun m ↦ m ∣ p * x.val)
    (pow_succ' p (n + 1))).mp hd
  have hd := (Nat.mul_dvd_mul_iff_left (Fact.out : p.Prime).pos).mp hd'
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [← map_natCast (modMap p n), ZMod.natCast_zmod_val] at he
  exact he

namespace ReducedCoordinates

omit [Fact p.Prime] in
def red (e : Trivialization L U (Vectors p d (n + 1))) (a : V ⟶ U) :
    Sections L V →+ LocallyConstant (space V).obj (Vectors p d n) where
  toFun w := LocallyConstant.map (fun m ↦ modMap p n ∘ m) (e.coordinates a w)
  map_zero' := by
    rw [map_zero]
    exact LocallyConstant.ext fun x ↦ funext fun j ↦ map_zero (modMap p n)
  map_add' u v := by
    rw [map_add]
    exact LocallyConstant.ext fun x ↦ funext fun j ↦
      map_add (modMap p n) (e.coordinates a u x j) (e.coordinates a v x j)

theorem kernel_iff (h : (p ^ ((n + 1) + 1) • 𝟙 L) = 0) (hq : IsReductionQuotient f p n)
    (e : Trivialization L U (Vectors p d (n + 1))) (a : V ⟶ U) (w : Sections L V) :
    f.hom.app (op V) w = 0 ↔ red e a w = 0 := by
  constructor
  · intro hw
    refine LocallyConstant.ext fun x ↦ funext fun j ↦ mod_eq_of_torsion _ ?_
    have hzero := congrArg (fun z ↦ e.coordinates a z x j) (hq.torsion h w hw)
    rw [map_nsmul, smul_apply, Pi.smul_apply, map_zero] at hzero
    exact hzero
  · intro hw
    have exists_root (x : ZMod (p ^ ((n + 1) + 1))) :
        ∃ y : ZMod (p ^ ((n + 1) + 1)), modMap p n x = 0 → p ^ (n + 1) • y = x := by
      by_cases h : modMap p n x = 0
      · obtain ⟨y, hy⟩ := lift_zero x h
        exact ⟨y, fun _ ↦ hy⟩
      exact ⟨0, fun hh ↦ (h hh).elim⟩
    choose l hl using exists_root
    let z := LocallyConstant.map (fun v ↦ l ∘ v) (e.coordinates a w)
    have hz : p ^ (n + 1) • (e.coordinates a).symm z = w := by
      apply (e.coordinates a).injective
      rw [map_nsmul, AddEquiv.apply_symm_apply]
      refine LocallyConstant.ext fun x ↦ funext fun j ↦ ?_
      rw [smul_apply, Pi.smul_apply]
      exact hl _ (congrArg (fun k ↦ k x j) hw)
    rw [← hz, ← multiple_app]
    exact ConcreteCategory.congr_hom (congrArg (fun k ↦ k.hom.app (op V)) hq.choose) _

theorem equal_iff (h : (p ^ ((n + 1) + 1) • 𝟙 L) = 0) (hq : IsReductionQuotient f p n)
    (e : Trivialization L U (Vectors p d (n + 1))) (a : V ⟶ U) (u v : Sections L V) :
    f.hom.app (op V) u = f.hom.app (op V) v ↔ red e a u = red e a v := by
  rw [← sub_eq_zero, ← map_sub, kernel_iff h hq e, map_sub, sub_eq_zero]

end ReducedCoordinates
end ScottishEighteen.Affinoid.Site
end
