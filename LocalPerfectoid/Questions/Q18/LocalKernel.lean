module
public import LocalPerfectoid.Questions.Q18.TransitionTest

/-! # The local kernel of coefficient reduction -/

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
variable {L K G : AbSheaf (S := S)} {p d n : ℕ} [Fact p.Prime]

theorem lift_zero (x : ZMod (p ^ ((n + 1) + 1))) (h : modMap p n x = 0) :
    ∃ y : ZMod (p ^ ((n + 1) + 1)), p ^ (n + 1) • y = x := by
  have he : (x.val : ZMod (p ^ (n + 1))) = 0 := by
    rw [← map_natCast (modMap p n), ZMod.natCast_zmod_val, h]
  obtain ⟨b, hb⟩ := (ZMod.natCast_eq_zero_iff _ _).mp he
  exact ⟨b, by rw [nsmul_eq_mul, ← Nat.cast_mul, ← hb, ZMod.natCast_zmod_val]⟩

theorem Reduction.kernel {f : L ⟶ K} (h : Reduction f p d n U)
    (w : Sections L U) (hw : f.hom.app (op U) w = 0) :
    ∃ z : Sections L U, p ^ (n + 1) • z = w := by
  obtain ⟨e, g, he⟩ := h
  have exists_root (x : ZMod (p ^ ((n + 1) + 1))) :
      ∃ y : ZMod (p ^ ((n + 1) + 1)), modMap p n x = 0 → p ^ (n + 1) • y = x := by
    by_cases h : modMap p n x = 0
    · obtain ⟨y, hy⟩ := lift_zero x h
      exact ⟨y, fun _ ↦ hy⟩
    exact ⟨0, fun hh ↦ (h hh).elim⟩
  choose l hl using exists_root
  let z := LocallyConstant.map (fun v ↦ l ∘ v) (e.coordinates (𝟙 U) w)
  refine ⟨(e.coordinates (𝟙 U)).symm z, (e.coordinates (𝟙 U)).injective ?_⟩
  rw [map_nsmul, AddEquiv.apply_symm_apply]
  refine LocallyConstant.ext fun x ↦ funext fun j ↦ ?_
  rw [smul_apply, Pi.smul_apply]
  apply hl
  have hx := he (𝟙 U) w x
  rw [hw, map_zero] at hx
  exact (congrFun hx j).symm

omit [Fact p.Prime] in
theorem multiple_app (L : AbSheaf (S := S)) (m : ℕ) (w : Sections L U) :
    (m • 𝟙 L).hom.app (op U) w = m • w := by
  induction m with
  | zero => rw [zero_smul, zero_smul]; rfl
  | succ m ih =>
    rw [succ_nsmul, succ_nsmul]
    change (m • 𝟙 L).hom.app (op U) w + w = _
    rw [ih]

variable [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]
    (h : FiniteLocal L (Vectors p d (n + 1))) (h' : FiniteLocal K (Vectors p d n))
    (f : L ⟶ K)

include h' in
theorem annihilate : (p ^ (n + 1) • 𝟙 L) ≫ f = 0 := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext X
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro w
  let Z := X.unop
  change f.hom.app (op Z) ((p ^ (n + 1) • 𝟙 L).hom.app (op Z) w) = 0
  rw [multiple_app, map_nsmul]
  choose T a t ha he using trivial_at h' Z
  have hc : Sieve.ofArrows T a ∈ etaleSite S Z := by
    apply Precoverage.generate_mem_toGrothendieck
    rw [Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff]
    exact fun u ↦ ⟨u, t u, ha u⟩
  apply ((forget_sheaf K).isSheafFor _ hc).isSeparatedFor.ext
  rintro _ _ ⟨u⟩
  change K.obj.map (a u).op (p ^ (n + 1) • f.hom.app (op Z) w) = K.obj.map (a u).op 0
  obtain ⟨e⟩ := he u
  apply (e.coordinates (𝟙 _)).injective
  rw [map_nsmul, map_zero, map_nsmul, map_zero]
  refine LocallyConstant.ext fun x ↦ funext fun j ↦ ?_
  rw [smul_apply, Pi.smul_apply, nsmul_eq_mul,
    (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl, zero_mul]
  rfl

include h h' in
theorem kill_kernel [Epi f] (g : L ⟶ G) (hg : (p ^ (n + 1) • 𝟙 L) ≫ g = 0)
    (x : Sections L U) (hx : f.hom.app (op U) x = 0) : g.hom.app (op U) x = 0 := by
  choose T a t ha he using reduction_at h h' f ((lifts_iff_epi h h' f).mpr inferInstance) U
  have hc : Sieve.ofArrows T a ∈ etaleSite S U := by
    apply Precoverage.generate_mem_toGrothendieck
    rw [Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff]
    exact fun u ↦ ⟨u, t u, ha u⟩
  apply ((forget_sheaf G).isSheafFor _ hc).isSeparatedFor.ext
  rintro _ _ ⟨u⟩
  change G.obj.map (a u).op (g.hom.app (op U) x) = G.obj.map (a u).op 0
  obtain ⟨z, hz⟩ := (he u).kernel (L.obj.map (a u).op x)
    (by rw [NatTrans.naturality_apply, hx, map_zero])
  rw [← NatTrans.naturality_apply, ← hz, map_zero, ← multiple_app]
  exact ConcreteCategory.congr_hom (congrArg (fun k ↦ k.hom.app (op (T u))) hg) z

end ScottishEighteen.Affinoid.Site
end
