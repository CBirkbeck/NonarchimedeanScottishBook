module

public import LocalPerfectoid.Questions.Q18.RepresentLocal

/-! # Local representation above a trivializing chart -/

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

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

theorem local_above (h : FiniteLocal L M) (p : (overBase S).obj) :
    ∃ (A B D : Chart) (l : Hom (std S) A) (s : Hom A B) (t : Hom A D) (V : Set (std S).Val)
      (he : IsEtaleLocalDescription (morphism s ≫ morphism l))
      (hg : IsEtaleLocalDescription (morphism t ≫ morphism l)),
      IsStablyUniform A.R ∧ Open l V ∧ V ∈ spaRationalFamily S.plus ∧
      p ∈ Set.range (map l).base ∧ s.IsFiniteEtale ∧ Function.Surjective (map s).base ∧
      t.IsFiniteEtale ∧ ∃ z : L.obj.obj (op (object hg)),
        Above (object he) (L.obj ⋙ forget _) z := by
  obtain ⟨A, U, l, s, V, he, ha, hl, hV, hp, hs, hq, ⟨N⟩⟩ := local_model h p
  have : PreAdicSpace.IsOpenImmersion (morphism l).hom := hl.immersion
  let r : overBase A.pair ⟶ overBase S := morphism l
  have : PreAdicSpace.IsOpenImmersion r.hom := hl.immersion
  obtain ⟨B, C, u, x, hb, hx⟩ := normalize_pair r (T := A.pair) hs hq he N
  obtain ⟨D, z, hz⟩ := above_standard r (P := L.obj ⋙ forget _) (u := u) (x := x)
    (forget_sheaf L) hb hx
  exact ⟨A, chart A.pair B, chart A.pair D, l, baseMap A.pair B, baseMap A.pair D, V,
    etale ((probe r).obj (op B)), etale ((probe r).obj (op D)), ha, hl, hV, hp,
    Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _, hb,
    Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _, z, hz⟩

end ScottishEighteen.Affinoid.Site
end
