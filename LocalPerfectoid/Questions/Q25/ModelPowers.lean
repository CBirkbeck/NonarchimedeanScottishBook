module
public import LocalPerfectoid.Questions.Q25.ModelSubchart

/-! # Locally approximable perfectoid models satisfy the pathwise power test -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Model

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function

open Topology TopologicalSpace UniformSpace CategoryTheory Filter
open ScottishTwentyOne.Tilde ScottishTwentyFive.Eventual.Local

open TauCeti.Huber.PairOfDefinition
variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [IsTateRing A]
variable {B C : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsTateRing B]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [CompleteSpace C] [T2Space C] [IsTateRing C]
    (R : Pair C) (S : Pair B)
    (hs : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
variable (P : ℕ → PairOfDefinition A) (v : ℕ → A →+* B) (hc : ∀ n, Continuous (v n))
    (hp : ∀ n a, a ∈ powerBoundedSubring A → v n a ∈ S.plus)

variable (f : A →+* A) (hv : ∀ n a, v (n + 1) (f a) = v n a)
    (e : spa S.plus ≃ₜ Isometric.compatible f)
    (he : ∀ y i, ((e y).val i).val = ValuationSpectrum.comap (v i) y.val)

include hQ in
theorem small_open {U : Opens (spa S.plus)} (hU : U ∈ spaRationalOpens S.plus) :
    IsOpen {z : LocalSections S Q U | IsTopologicallyNilpotent z} := by
  obtain ⟨D, _, _, _, _, _, _, g, hg, -, -⟩ := rational_bounds S Q hQ hU
  have he : {z : LocalSections S Q U | IsTopologicallyNilpotent z} =
      g ⁻¹' {z : D | IsTopologicallyNilpotent z} := by
    ext z
    change IsTopologicallyNilpotent z ↔ IsTopologicallyNilpotent (g z)
    refine ⟨fun h ↦ h.map hg.continuous, fun h ↦ ?_⟩
    rw [IsTopologicallyNilpotent, hg.tendsto_nhds_iff, map_zero]
    simpa only [Function.comp_def, map_pow, IsTopologicallyNilpotent] using h
  rw [he]
  exact isOpen_setOf_isTopologicallyNilpotent.preimage hg.continuous

omit [CompleteSpace A] in
theorem approximate_power (hl : LocallyApproximable S hs Q hQ P v hc hp)
    (y : spa S.plus) (b : B) (m : ℕ) :
    ∃ (n : ℕ) (U : Opens (spa S.plus)) (V : Opens (Space A))
      (h : U ≤ (Opens.map (spaComapTopHom (v n) (hc n) (hp n))).obj V)
      (z : Sections (P n) V), y ∈ U ∧ IsTopologicallyNilpotent
        (coeff S Q U (b ^ m) - (pull S hs Q hQ (P n) (v n) (hc n) (hp n) h z) ^ m) := by
  obtain ⟨U, hy, hd⟩ := hl y b
  obtain ⟨q, hq, hyq, hU⟩ := exists_presentation_mem_spaBasicOpen_le Q hy
  let U' := spaBasicOpen S.plus q.num q.den
  let d := (presentationLimitMap (P := Q) hU).hom.val
  let l := fun z ↦ coeff S Q U' (b ^ m) - (d z) ^ m
  have hd' : Continuous d := (presentationLimitMap (P := Q) hU).hom.property
  have hl' : Continuous l := continuous_const.sub (hd'.pow _)
  have he : l (coeff S Q U b) = 0 := by unfold l d; rw [restrict_coeff, map_pow, sub_self]
  have hopen := (small_open S Q hQ (spaBasicOpen_mem_spaRationalOpens hq)).preimage hl'
  obtain ⟨_, ht, n, V, h, z, rfl⟩ := mem_closure_iff.mp hd _ hopen
    (by rw [Set.mem_preimage, he]; exact IsTopologicallyNilpotent.zero)
  refine ⟨n, U', V, hU.trans h, z, hyq, ?_⟩
  have he' : d (pull S hs Q hQ (P n) (v n) (hc n) (hp n) h z) =
      pull S hs Q hQ (P n) (v n) (hc n) (hp n) (hU.trans h) z := by
    let t := presentationLimitComap (P := P n) (P' := Q) (v n) (hc n) (hp n)
      S.isRingOfIntegralElements.isPowerBounded_of_mem (hs.isSheaf Q hQ) V
    exact congrArg (fun f ↦ f.hom.val z)
      (show (t ≫ presentationLimitMap h) ≫ presentationLimitMap hU =
        t ≫ presentationLimitMap (hU.trans h) by rw [Category.assoc, presentationLimitMap_comp])
  rw [← he']
  exact ht

include hv he in
/-- The neighbourhood needed to approximate a scalar may depend on both
that scalar and the point of the inverse limit. -/
theorem path_powers (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p B]
    (hl : LocallyApproximable S hs Q hQ P v hc hp) : PathPowers f p := by
  intro x a m
  obtain ⟨y, rfl⟩ := e.surjective x
  let r : powerBoundedSubring B := ⟨v 0 a,
    S.isRingOfIntegralElements.le_powerBoundedSubring (hp 0 _ a.property)⟩
  obtain ⟨b, hb⟩ := chart_root (p := p) S y r m
  obtain ⟨n, U, V, h, z, hy, ht⟩ := approximate_power S hs Q hQ P v hc hp hl y b (p ^ m)
  have h₀ (i : ℕ) : v i ((f ^ i) a) = v 0 a := by
    induction i with
    | zero => rfl
    | succ n ih => rw [pow_succ']; exact (hv n _).trans ih
  refine ⟨n, ?_⟩
  rw [he]
  exact replace_local S hs Q hQ (P n) (v n) (hc n) (hp n) h y hy ((f ^ n) a) b (p ^ m)
    z (by rw [h₀]; exact hb) ht

end ScottishTwentyFive.Eventual.Model
end
