module

public import LocalPerfectoid.Shared.AdicTowerGerms

/-!
# Local density for a constant tower

For a morphism from an affinoid test chart, pull back the sections of *every*
open set through which it factors. This allows more approximants than the
tilde-limit definition, which only uses affinoid opens. The obstruction below
uses a single point of the chart and a rational open in its image.
-/

@[expose] public section

namespace LocalPerfectoid.ScottishBook.Tower
noncomputable section

open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open CategoryTheory TopologicalSpace Opposite

variable {A R : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [CompleteSpace A] [T0Space A]
    {P : PairOfDefinition A} {Ap : Subring A}
    (hA : ∀ ⦃a : A⦄, a ∈ Ap → IsPowerBounded a) (hP : P.ringOfDefinition ≤ Ap)
    [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [CompleteSpace R] [T0Space R] {Q : PairOfDefinition R} {Rp : Subring R}
    (hR : ∀ ⦃r : R⦄, r ∈ Rp → IsPowerBounded r) (hQ : Q.ringOfDefinition ≤ Rp)

abbrev chart (P : PairOfDefinition A) (Ap : Subring A)
    (hA : ∀ ⦃a : A⦄, a ∈ Ap → IsPowerBounded a) (hP : P.ringOfDefinition ≤ Ap) :=
  presentationLimitPreAdicSpace P Ap hA hP

/-- Restrict the pullback of a section to the top open of the chart. -/
abbrev localPull {X Y : PreAdicSpace} (f : Y ⟶ X)
    (V : Opens X) (hf : ∀ y, f.base y ∈ V) :=
  (PreAdicSpace.toRingPresheafedSpaceHom f.toHom).c.app (op V) ≫
    Y.toRingPresheafedSpace.presheaf.map
      (homOfLE (show ⊤ ≤ (Opens.map f.base).obj V from fun y _ => hf y)).op

theorem localPull_germ {X Y : PreAdicSpace} (f : Y ⟶ X)
    (V : Opens X) (hf : ∀ y, f.base y ∈ V) (s : X.toRingPresheafedSpace.presheaf.obj (op V))
    (y : Y) :
    Y.toRingPresheafedSpace.presheaf.germ ⊤ y (Opens.mem_top y) (localPull f V hf s) =
      f.stalkMap y (X.toRingPresheafedSpace.presheaf.germ V (f.base y) (hf y) s) := by
  rw [f.stalkMap_germ_apply]
  exact Y.toRingPresheafedSpace.presheaf.germ_res_apply
    (homOfLE (show ⊤ ≤ (Opens.map f.base).obj V from fun y _ => hf y)) y (Opens.mem_top y) _

variable (f : chart Q Rp hR hQ ⟶ chart P Ap hA hP)

/-- The union of the images of sections from all factoring open subspaces.
The whole union is taken in the actual ring of the domain chart. -/
def fromOpens : Set R :=
  {r | ∃ (V : Opens (chart P Ap hA hP)) (hf : ∀ y, f.base y ∈ V)
      (s : (chart P Ap hA hP).toRingPresheafedSpace.presheaf.obj (op V)),
      (presentationLimitPreAdicSpaceTopIso Q Rp hR hQ).hom.val (localPull f V hf s) = r}

theorem top_germ (x : spa Rp)
    (s : ((chart Q Rp hR hQ).toPresheafedSpace.presheaf.obj (op ⊤)).obj) :
    presentationLimitGlobalGerm Q Rp x
        ((presentationLimitPreAdicSpaceTopIso Q Rp hR hQ).hom.val s) =
      (chart Q Rp hR hQ).toRingPresheafedSpace.presheaf.germ ⊤ x (Opens.mem_top x) s := by
  let Y := chart Q Rp hR hQ
  let e := presentationLimitPreAdicSpaceTopIso Q Rp hR hQ
  have hi := presentationLimitAppTop_comp_germ Q Rp hR hQ (𝟙 Y) x
  rw [presentationLimitAppTop_id] at hi
  have he := RingHom.congr_fun hi (e.hom.val s)
  erw [RingHom.comp_apply, RingHom.comp_apply, presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply]
    at he
  erw [PreAdicSpace.stalkMap_id] at he
  exact he.symm

theorem map_germ (x : spa Rp) (a : A) :
    presentationLimitGlobalGerm Q Rp x (presentationLimitHomRingHom P Ap hA hP Q Rp hR hQ f a) =
      (f.stalkMap x).hom (presentationLimitGlobalGerm P Ap (f.base x) a) := by
  rw [presentationLimitHomRingHom_eq_comp_presentationLimitAppTop,RingHom.comp_apply,
    top_germ]
  exact RingHom.congr_fun (presentationLimitAppTop_comp_germ P Ap hA hP f x) a

theorem valuation_fromOpens
    (q : P.Presentation) (hq : IsOpen (Ideal.span (q.num : Set A) : Set A))
    (hi : ∀ z ∈ spaBasicOpen Ap q.num q.den, ∃ y, f.base y = z)
    (x : spa Rp) (hx : f.base x ∈ spaBasicOpen Ap q.num q.den)
    (a b c : A)
    (h : LowerBound (rationalLocalizationPoint hP q (f.base x) hx)
      (coeff q a) (coeff q b) (coeff q c))
    {r : R} (hr : r ∈ fromOpens hA hP hR hQ f) :
    let j := presentationLimitHomRingHom P Ap hA hP Q Rp hR hQ f
    x.val.toValuativeRel.vle (j c) (j a * r - j b) := by
  obtain ⟨V,hV,s,rfl⟩ := hr
  have hv : spaBasicOpen Ap q.num q.den ≤ V := by
    intro z hz
    obtain ⟨y,hy⟩ := hi z hz
    exact hy ▸ hV y
  have H := lower_germ hA hP q hq (f.base x) hx a b c h V hv s
  dsimp only at H ⊢
  erw [← comap_presentationLimitGlobalGerm Q Rp hR hQ x, comap_vle,map_sub,map_mul,
    map_germ hA hP hR hQ f,map_germ hA hP hR hQ f,map_germ hA hP hR hQ f,
    top_germ hR hQ x (localPull f V hV s),localPull_germ f V hV s x]
  erw [← presentationLimitPreAdicSpace_stalkValuation P Ap hA hP (f.base x),
    f.stalkValuation_eq_comap,comap_vle,map_sub,map_mul,
    presentationLimitPreAdicSpace_stalkValuation] at H
  exact H


/-- If a self-map takes the whole spectrum into the displayed rational open,
on which the chart is surjective, a lower bound at one adic point against
*global coefficients* obstructs local density on the chart. -/
theorem no_density
    (q : P.Presentation) (hq : IsOpen (Ideal.span (q.num : Set A) : Set A))
    (hi : ∀ z ∈ spaBasicOpen Ap q.num q.den, ∃ y, f.base y = z)
    (φ : A →+* A) (hc : Continuous φ) (hp : ∀ a ∈ Ap, φ a ∈ Ap)
    (hsub : ∀ x, spaComap φ hc Ap Ap hp x ∈ spaBasicOpen Ap q.num q.den)
    (w : spa Ap) (a b c : A)
    (h : LowerBound w.val (φ a) (φ b) (φ c))
    (hne : ¬ w.val.toValuativeRel.vle (φ c) 0)
    (he : ∃ y, presentationLimitHomRingHom P Ap hA hP Q Rp hR hQ f a * y =
      presentationLimitHomRingHom P Ap hA hP Q Rp hR hQ f b) :
    ¬ Dense (fromOpens hA hP hR hQ f) := by
  let j := presentationLimitHomRingHom P Ap hA hP Q Rp hR hQ f
  obtain ⟨x,hx⟩ := hi _ (hsub w)
  have hv : (x : spa Rp).val.valuation 0 < (x : spa Rp).val.valuation (j c) := by
    apply lt_of_not_ge
    rw [valuation_le_iff]
    intro h0
    have hw : (f.base x : spa Ap).val.toValuativeRel.vle c 0 := by
      rw [base_eq_comap_presentationLimitHomRingHom,comap_vle,map_zero]
      exact h0
    rw [hx,spaComap_val,comap_vle,map_zero] at hw
    exact hne hw
  let W := {r : R | (x : spa Rp).val.valuation (j a*r-j b) < (x : spa Rp).val.valuation (j c)}
  have ho : IsOpen W :=
    by
      have hcv := (isContinuous_def _).mp ((mem_spa_iff _ _).mp (x : spa Rp).property).1
      have hh := hcv.isOpen_lt_div (j c) (c := 1) (by simp)
      rw [map_one] at hh
      simp only [div_one] at hh
      exact hh.preimage (show Continuous (fun r : R => j a*r-j b) from (continuous_const.mul continuous_id).sub continuous_const)
  obtain ⟨y,hy⟩ := he
  have hw : y ∈ W := by
    change (x : spa Rp).val.valuation (j a*y-j b) < _
    rw [show j a * y = j b from hy, sub_self]
    exact hv
  intro hd
  obtain ⟨r,hr,hr'⟩ := hd.exists_mem_open ho ⟨y,hw⟩
  apply (not_le.mpr (show (x : spa Rp).val.valuation (j a*r-j b) <
    (x : spa Rp).val.valuation (j c) from hr'))
  rw [valuation_le_iff]
  have hb := lower_chart hA hP φ hc hp q hsub w a b c h
  have hem : f.base x ∈ spaBasicOpen Ap q.num q.den := hx.symm ▸ hsub w
  refine valuation_fromOpens hA hP hR hQ f q hq hi x hem a b c ?_ hr
  revert hem
  rw [hx]
  exact fun _ => hb

end
end LocalPerfectoid.ScottishBook.Tower
