module

public import LocalPerfectoid.Questions.Q18.FramePoint
public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-! # Pointwise tests for frames, and local lifts for locally surjective maps -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open Frames FibreSite AlgebraicGeometry

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {L : AbSheaf (S := S)} {U V Z : Etale S} {p d n : ℕ}
    [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]
    {T W C : Covers S}

omit [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] in
/-- The full frame predicate can equivalently be tested at all points
of all local trivializations on the small étale site. -/
theorem frame_iff (w : Fin d → Sections L U) :
    FrameTest L p d n U w ↔
      ∀ ⦃V : Etale S⦄ (a : V ⟶ U) (e : Trivialization L V (Vectors p d n))
        (v : (space V).obj), IsBasis p n
          (fun j ↦ e.coordinates (𝟙 _) (L.obj.map a.op (w j)) v) := by
  constructor
  · intro h V a e v
    exact test_point e (𝟙 _) (pullFrame a (⟨w, h⟩ : FullFrame L p d n U)) v
  · rintro h V a e m ⟨v⟩ hm
    have he : (fun j ↦ e.coordinates (𝟙 _) (L.obj.map a.op (w j)) v) = m := by
      funext j
      rw [hm, e.section_eq]
      rfl
    exact he ▸ h a e v

omit [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] in
/-- Every locally surjective morphism of abelian sheaves in Mathlib's
sense satisfies the local lifting hypothesis used for the frame tower. -/
theorem hasLocalLifts {K : AbSheaf (S := S)} (f : L ⟶ K) [Sheaf.IsLocallySurjective f] :
    HasLocalLifts f := by
  intro U hu z
  by_cases hz : z = 0
  · exact ⟨U, 𝟙 _, 0, hu, by rw [hz, map_zero, map_zero]⟩
  by_contra h
  apply hz
  have hc : Presheaf.imageSieve f.hom z ∈ etaleSite S U :=
    Presheaf.imageSieve_mem (etaleSite S) f.hom z
  apply ((forget_sheaf K) _ hc).isSeparatedFor.ext
  rintro V a ⟨w, hw⟩
  have : IsEmpty (space V).obj := not_nonempty_iff.mp fun hv ↦ h ⟨V, a, w, hv, hw⟩
  exact (empty_section (forget_sheaf K) V).unique True.intro True.intro

end ScottishEighteen.Affinoid.Site
end
