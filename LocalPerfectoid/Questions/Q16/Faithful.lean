module

public import LocalPerfectoid.Questions.Q16.Atlas

/-! # Separation for affinoid perfectoid tests -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.AdicSpace TauCeti.ValuationSpectrum
open CategoryTheory Site Set Opposite
open scoped Topology

variable {p : ℕ} [Fact p.Prime] {X Y : Aff p}

theorem zero_of_supports (X : Aff p) (a : X.R)
    (h : ∀ x, a ∈ (affPoints X x).val.supp) : a = 0 := by
  have : IsUniform X.R := IsPerfectoidTateRing.isUniform p
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := X.R)
  by_contra he
  have hn : ({a}ᶜ : Set X.R) ∈ 𝓝 (0 : X.R) :=
    isClosed_singleton.isOpen_compl.mem_nhds (show (0 : X.R) ≠ a from Ne.symm he)
  obtain ⟨n, hn⟩ := (IsUniform.isBounded_powerBoundedSubring (A := X.R)).exists_pow_mul_subset
    hπ.isTopologicallyNilpotent hn
  let u := (hπ.isUnit.pow n).unit
  have hb : (↑u⁻¹ : X.R) * a ∈ X.integral.plus := by
    apply X.integral.isRingOfIntegralElements.mem_of_forall_vle_one
    intro v hv
    obtain ⟨x, hx⟩ := (affPoints X).surjective ⟨v, hv⟩
    have ha := h x
    rw [hx] at ha
    have hmul : (↑u⁻¹ : X.R) * a ∈ v.supp := v.supp.mul_mem_left _ ha
    rw [← valuation_le_iff, map_one]
    rw [supp_eq_valuation_supp, Valuation.mem_supp_iff] at hmul
    rw [hmul]
    exact zero_le_one
  have hx := hn (Set.mul_mem_mul (Set.mem_singleton (π ^ n))
    (X.integral.isRingOfIntegralElements.le_powerBoundedSubring hb))
  change (u : X.R) * ((↑u⁻¹ : X.R) * a) ≠ a at hx
  exact hx (by simp)

theorem vMap_injective : Function.Injective (fun f : X ⟶ Y ↦ vMap p f) := by
  intro f g e
  let J := vTopology p
  let t : (rep X).obj (op X) := ⟨𝟙 X⟩
  have he : (toSheafify J (rep Y)).app (op X) ⟨f⟩ =
      (toSheafify J (rep Y)).app (op X) ⟨g⟩ := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun m ↦ m.hom) e) (op X))
      ((toSheafify J (rep X)).app (op X) t)
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (toSheafify_naturality J (uliftYoneda.{1}.map f)) (op X)) t
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (toSheafify_naturality J (uliftYoneda.{1}.map g)) (op X)) t
    have h' := (h₁.trans h).trans h₂.symm
    change (toSheafify J (rep Y)).app (op X) ⟨𝟙 X ≫ f⟩ =
      (toSheafify J (rep Y)).app (op X) ⟨𝟙 X ≫ g⟩ at h'
    rwa [Category.id_comp, Category.id_comp] at h'
  obtain ⟨I, _, Z, q, hq, hc⟩ := Site.finite_of_mem (underlying p)
    (Presheaf.equalizerSieve_mem J (toSheafify J (rep Y)) _ _ he)
  apply pullRing_injective
  apply RingHom.ext
  intro y
  apply sub_eq_zero.mp
  apply zero_of_supports
  intro x
  obtain ⟨i, z, rfl⟩ := hc x
  have hh : q i ≫ f = q i ≫ g := congrArg ULift.down (hq i)
  have hl := congrArg pullRing hh
  rw [pullRing_comp, pullRing_comp] at hl
  erw [pullRing_supp, map_sub, sub_eq_zero.mpr (RingHom.congr_fun hl y)]
  exact Ideal.zero_mem _

end ScottishSixteen.Support.Perf
end
