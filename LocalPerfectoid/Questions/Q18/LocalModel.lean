module

public import LocalPerfectoid.Questions.Q18.Ordinary

/-! # Local models of a finite local system -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)

variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [CompleteSpace R]
  [T2Space R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {L : AbSheaf (S := S)} {M : Type} [AddCommGroup M]
    {A B : Chart} {X Y : Etale S}

abbrev std (S : Pair R) : Chart := ⟨R, S,
  isSheafyForEveryPresentation_of_isStablyUniform S.isRingOfIntegralElements⟩

/-- A finite local system with the prescribed fibre, allowing arbitrary
jointly surjective étale trivializations. -/
def FiniteLocal (L : AbSheaf (S := S)) (M : Type) [AddCommGroup M] [Finite M] : Prop :=
  ∀ p : (overBase S).obj, ∃ (X : Etale S) (x : (space X).obj),
    X.obj.hom.hom.base x = p ∧ Nonempty (Trivialization L X M)

omit [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] in
theorem ordinary_of_factors (e : Trivialization L Y M)
    (h : ∀ z, z ∈ Chart.factors Y.obj.hom X.obj.hom) : Ordinary L M X := by
  intro z
  obtain ⟨U, u, v, hu, hz, hv⟩ := h z
  let T := object ((etale X).isOpenImmersion_comp u)
  let i : T ⟶ X := over u rfl
  let j : T ⟶ Y := over v hv
  exact ⟨T, i, hu, hz, ⟨e.pull j⟩⟩

theorem stable [IsStablyUniform A.R] {x : Hom A B} (h : x.IsFiniteEtale) :
    IsStablyUniform B.R := by
  let _ := x.toRingHom.toAlgebra
  have : Module.Finite A.R B.R := h.finite
  have : Algebra.Etale A.R B.R := h.etale
  have : IsModuleTopology A.R B.R := h.isModuleTopology
  exact ScottishNine.stablyUniform_finite_etale_complete (A := A.R)

/-- At every base point of a finite local system on the full small étale
site there is a rational neighbourhood and a finite étale surjection
above it on which the system is represented by an actual finite étale
pair, naturally for arbitrary small étale tests. -/
theorem local_model [Finite M] (h : FiniteLocal L M) (p : (overBase S).obj) :
    ∃ (A B : Chart) (l : Hom (std S) A) (s : Hom A B) (V : Set (std S).Val)
      (he : IsEtaleLocalDescription (morphism s ≫ morphism l)),
      IsStablyUniform A.R ∧ Open l V ∧ V ∈ spaRationalFamily S.plus ∧
      p ∈ Set.range (map l).base ∧ s.IsFiniteEtale ∧ Function.Surjective (map s).base ∧
      Nonempty (Model (L.obj ⋙ forget _) he) := by
  obtain ⟨Y, y, rfl, ⟨e⟩⟩ := h p
  obtain ⟨A, B, l, s, V, ha, hl, hV, hp, hs, hq, hf⟩ := Chart.dominance (A := std S) (etale Y) y
  have : PreAdicSpace.IsOpenImmersion (morphism l).hom := hl.immersion
  have he : IsEtaleLocalDescription (morphism s ≫ morphism l) :=
    (IsEtaleLocalDescription.of_isFiniteEtale
    (isFiniteEtale_comapOfPair _ _ _ hs)).comp_isOpenImmersion
      (morphism l) (IsAnalytic.ofPair _ _)
  have := stable hs
  exact ⟨A, B, l, s, V, he, ha, hl, hV, hp, hs, hq,
    ordinary he (ordinary_of_factors (X := object he) e hf)⟩

end ScottishEighteen.Affinoid.Site
end
