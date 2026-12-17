module
public import LocalPerfectoid.Questions.Q25.ModelGlue

/-! # Local scalar approximation by actual finite-stage pullbacks -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Model

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function

open Topology TopologicalSpace UniformSpace CategoryTheory Filter
open ScottishTwentyOne.Tilde ScottishTwentyFive.Eventual.Local

variable {B C : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsTateRing B]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [CompleteSpace C] [T2Space C] [IsTateRing C]
    (R : Pair C) (S : Pair B)
    (hs : IsSheafyForEveryPresentation S.plus)
    (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (θ : C →+* B) (hθ : Continuous θ) (hθp : ∀ a ∈ R.plus, θ a ∈ S.plus)

local notation "F" => spaComapTopHom θ hθ hθp
local notation "V⁻" => Functor.obj (Opens.map F)

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [IsTateRing A]

section Composition
variable (hr : IsSheafyForEveryPresentation R.plus) (P : PairOfDefinition A)
    (φ : A →+* C) (hc : Continuous φ) (hp : ∀ a ∈ powerBoundedSubring A, φ a ∈ R.plus)
    (ψ : A →+* B) (hd : Continuous ψ) (hq : ∀ a ∈ powerBoundedSubring A, ψ a ∈ S.plus)
    (he : θ.comp φ = ψ) (hsur : Surjective (spaComapTopHom θ hθ hθp))
    {U : Opens (spa S.plus)} {V : Opens (spa R.plus)} {Z : Opens (Space A)}
    (h : U ≤ (Opens.map (spaComapTopHom ψ hd hq)).obj Z)
      (hU : (Opens.map (spaComapTopHom θ hθ hθp)).obj V ≤ U)

omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B]
    [IsUniformAddGroup C] [CompleteSpace C] [T2Space C] [CompleteSpace A] in
include he hsur hr hW hc hp in
theorem factor (z : Sections P Z) :
    (presentationLimitMap hU).hom.val (pull S hs Q hQ P ψ hd hq h z) ∈
      Set.range (sectionMap R S hs W Q hQ θ hθ hθp V) := by
  subst ψ
  have hV : V ≤ (Opens.map (spaComapTopHom φ hc hp)).obj Z := by
    intro x hx
    obtain ⟨y, rfl⟩ := hsur x
    have hy := h (hU hx)
    rw [map_spaComapTopHom_comp_obj φ hc hp hθ hθp] at hy
    exact hy
  refine ⟨pull R hr W hW P φ hc hp hV z, ?_⟩
  let l := presentationLimitComap (P := P) (P' := W) φ hc hp
    R.isRingOfIntegralElements.isPowerBounded_of_mem (hr.isSheaf W hW)
  let m := presentationLimitComap (P := W) (P' := Q) θ hθ hθp
    S.isRingOfIntegralElements.isPowerBounded_of_mem (hs.isSheaf Q hQ)
  let n := presentationLimitComap (P := P) (P' := Q) (θ.comp φ) hd hq
    S.isRingOfIntegralElements.isPowerBounded_of_mem (hs.isSheaf Q hQ)
  have hn : (l Z ≫ presentationLimitMap hV) ≫ m V =
      (n Z ≫ presentationLimitMap h) ≫ presentationLimitMap hU := by
    unfold l m n
    rw [Category.assoc, presentationLimitMap_comp_presentationLimitComap,
      presentationLimitComap_comp (P := P) (P' := W) φ hc hp
        R.isRingOfIntegralElements.isPowerBounded_of_mem (hr.isSheaf W hW) Z θ hθ hθp]
    simp only [Category.assoc, presentationLimitMap_comp]
  exact congrArg (fun f ↦ f.hom.val z) hn

end Composition

variable (P : ℕ → PairOfDefinition A) (v : ℕ → A →+* B) (hc : ∀ n, Continuous (v n))
    (hp : ∀ n a, a ∈ powerBoundedSubring A → v n a ∈ S.plus)

/-- Every scalar on every point's neighbourhood is approximable by
pullbacks of sections over finite-stage opens. The neighbourhood and
the presenting open can vary. -/
def LocallyApproximable : Prop :=
  ∀ y : spa S.plus, ∀ b : B, ∃ U : Opens (spa S.plus), y ∈ U ∧ coeff S Q U b ∈
    closure {z | ∃ (n : ℕ) (Z : Opens (Space A))
      (h : U ≤ (Opens.map (spaComapTopHom (v n) (hc n) (hp n))).obj Z),
      z ∈ Set.range (pull S hs Q hQ (P n) (v n) (hc n) (hp n) h)}

theorem locallyApproximable_of_dense (hd : Dense (⋃ i, Set.range (v i))) :
    LocallyApproximable S hs Q hQ P v hc hp := by
  intro y b
  refine ⟨⊤, Opens.mem_top y, ?_⟩
  apply closure_minimal _ (isClosed_closure.preimage (coeff_cont S Q ⊤)) (hd b)
  intro x hx
  apply subset_closure
  obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.mp hx
  have h : ⊤ ≤ (Opens.map (spaComapTopHom (v i) (hc i) (hp i))).obj ⊤ := fun _ _ ↦ trivial
  exact ⟨i, ⊤, h, scalar (P i) ⊤ a, pull_scalar S hs Q hQ (P i) (v i) (hc i) (hp i) h a⟩

omit [CompleteSpace A] in
include hW in
/-- A comparison map inducing a homeomorphism on the path spaces is
surjective under this local scalar approximation hypothesis. -/
theorem surjective_of_local [IsStablyUniform C] (hr : IsSheafyForEveryPresentation R.plus)
    (u : ℕ → A →+* C) (huc : ∀ n, Continuous (u n))
    (hup : ∀ n a, a ∈ powerBoundedSubring A → u n a ∈ R.plus)
    (he : ∀ n, θ.comp (u n) = v n) (hsur : Surjective F) (hi : IsInducing F)
    (hl : LocallyApproximable S hs Q hQ P v hc hp) : Surjective θ := by
  intro b
  apply global_lift R S hs W hW Q hQ θ hθ hθp hr hsur b
  intro x
  obtain ⟨y, rfl⟩ := hsur x
  obtain ⟨U, hy, hd⟩ := hl y b
  obtain ⟨V', hV', hU⟩ := Filter.mem_comap.mp
    (show (U : Set _) ∈ Filter.comap F (𝓝 (F y)) from hi.nhds_eq_comap y ▸ U.isOpen.mem_nhds hy)
  obtain ⟨O, hO, hO', hyO⟩ := mem_nhds_iff.mp hV'
  obtain ⟨q, hq, hyq, hq'⟩ := exists_presentation_mem_spaBasicOpen_le W
    (show F y ∈ (⟨O, hO'⟩ : Opens (spa R.plus)) from hyO)
  let V := spaBasicOpen R.plus q.num q.den
  have hV : V ∈ spaRationalOpens R.plus := spaBasicOpen_mem_spaRationalOpens hq
  have h : V⁻ V ≤ U := fun _ hz ↦ hU (hO (hq' hz))
  refine ⟨V, hV, hyq, ?_⟩
  rw [← restrict_coeff S Q h b]
  apply closure_minimal _
    ((sectionMap_closed R S hs W hW Q hQ θ hθ hθp hsur hV).isClosed_range.preimage
      (presentationLimitMap (P := Q) h).hom.property) hd
  rintro _ ⟨n, Z, hn, z, rfl⟩
  exact factor R S hs W hW Q hQ θ hθ hθp hr (P n) (u n) (huc n) (hup n)
    (v n) (hc n) (hp n) (he n) hsur hn h z

end ScottishTwentyFive.Eventual.Model
end
