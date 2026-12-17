module

public import LocalPerfectoid.Questions.Q18.PairGlue

/-! # Gluing finite étale pairs over two rational opens -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch

open TauCeti.Huber TauCeti.ValuationSpectrum

section Square

variable {A B C D : Type}
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsHuberRing D]
  {S : Pair A} {T : Pair B} {U : Pair C} {W : Pair D}
  {l : S.Hom T} {r : S.Hom U} {p : T.Hom W} {q : U.Hom W}
  {V V' : Set (spa S.plus)}

/-- A binary diagram with the geometric universal properties on both pieces
and their intersection, and the algebraic patching property. -/
structure Square (l : S.Hom T) (r : S.Hom U) (p : T.Hom W) (q : U.Hom W)
    (V V' : Set (spa S.plus)) : Prop where
  left : Represents l V
  right : Represents r V'
  overlap : Represents (p.comp l) (V ∩ V')
  comm : p.comp l = q.comp r
  patch : Patchable l.toRingHom r.toRingHom p.toRingHom q.toRingHom

theorem Square.fst (H : Square l r p q V V') : Represents p (l.spaComap ⁻¹' V') := by
  have h : l.spaComap ⁻¹' (V ∩ V') = l.spaComap ⁻¹' V' := by
    ext y
    exact and_iff_right (H.left.image y)
  rw [← h]
  exact H.left.relative H.overlap rfl

theorem Square.snd (H : Square l r p q V V') : Represents q (r.spaComap ⁻¹' V) := by
  have h : r.spaComap ⁻¹' (V ∩ V') = r.spaComap ⁻¹' V := by
    ext y
    exact and_iff_left (H.right.image y)
  rw [← h]
  exact H.right.relative H.overlap H.comm.symm

end Square
variable {A B C D X Y Z : Type}
  [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
  [IsTateRing D] [CompleteSpace D] [T2Space D]
  [CommRing X] [TopologicalSpace X] [IsTopologicalRing X] [IsHuberRing X]
  [CommRing Y] [TopologicalSpace Y] [IsTopologicalRing Y] [IsHuberRing Y]
  [CommRing Z] [UniformSpace Z] [IsUniformAddGroup Z] [IsTopologicalRing Z]
  [IsHuberRing Z] [T2Space Z] [CompleteSpace Z]
  {S : Pair A} {T : Pair B} {U : Pair C} {W : Pair D}
  {F : Pair X} {G : Pair Y} {K : Pair Z}
  {l : S.Hom T} {r : S.Hom U} {p : T.Hom W} {q : U.Hom W}
  {x : T.Hom F} {y : U.Hom G} {z : W.Hom K} {u : F.Hom K} {v : G.Hom K}

  {V V' : Set (spa S.plus)}

/-- Glue finite étale pairs with identified restrictions on the overlap.
Agreement over the original base suffices. -/
theorem Square.glue (H : Square l r p q V V')
    (hx : x.IsFiniteEtale) (hy : y.IsFiniteEtale)
    (hu : Represents u ((x.comp l).spaComap ⁻¹' V'))
    (hv : Represents v ((y.comp r).spaComap ⁻¹' V))
    (h : u.comp (x.comp l) = v.comp (y.comp r)) :
    ∃ (R : Type) (_ : CommRing R) (_ : UniformSpace R) (_ : IsUniformAddGroup R)
      (_ : IsTopologicalRing R) (_ : IsTateRing R) (_ : CompleteSpace R) (_ : T2Space R)
      (_ : IsStablyUniform R) (J : Pair R) (a : S.Hom J) (b : J.Hom F) (c : J.Hom G),
      a.IsFiniteEtale ∧ IsCompletedPushout l a x b ∧ IsCompletedPushout r a y c ∧
      Represents b (a.spaComap ⁻¹' V) ∧ Represents c (a.spaComap ⁻¹' V') ∧
      u.comp b = v.comp c ∧
      (∀ t t', b.toRingHom t = b.toRingHom t' → c.toRingHom t = c.toRingHom t' → t = t') ∧
      (∀ m n, u.toRingHom m = v.toRingHom n →
        ∃ t, b.toRingHom t = m ∧ c.toRingHom t = n) := by
  rw [Pair.Hom.spaComap_comp] at hu hv
  obtain ⟨z, hz, -⟩ := H.fst.lift Z K (u.comp x) (by
    rw [Pair.Hom.spaComap_comp]
    exact hu.image)
  change z.comp p = u.comp x at hz
  have hz' : z.comp q = v.comp y := by
    refine (H.right.lift Z K ((v.comp y).comp r) (fun w ↦ by
      rw [Pair.Hom.spaComap_comp]; exact H.right.image _)).unique ?_ rfl
    rw [Pair.Hom.comp_assoc, ← H.comm, ← Pair.Hom.comp_assoc, hz,
      Pair.Hom.comp_assoc, Pair.Hom.comp_assoc, h]
  obtain ⟨R, _, _, _, _, _, _, _, _, J, a, b, c, ha, hb, hc, hcb, hsep, hgl⟩ :=
    pair_glue H.patch hx hy (H.fst.pushout hu hz) (H.snd.pushout hv hz')
  exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, J, a, b, c, ha, hb, hc, H.left.preimage hb,
    H.right.preimage hc, hcb, hsep, hgl⟩

end ScottishEighteen.Patch
end
