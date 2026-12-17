module

public import LocalPerfectoid.Questions.Q18.Recover
public import LocalPerfectoid.Questions.Q18.AlgebraGlue
public import LocalPerfectoid.Questions.Q18.LaurentPatch
public import LocalPerfectoid.Questions.Q09.TateAscent

/-! # Gluing finite étale Huber pairs over a patching square -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch

open TauCeti.Huber TensorProduct

section Helpers

variable {A B X Y : Type}
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [IsTateRing B] [CompleteSpace B] [T2Space B]
  [CommRing X] [TopologicalSpace X] [IsTopologicalRing X] [IsHuberRing X]
  [CommRing Y] [UniformSpace Y] [IsUniformAddGroup Y] [IsTopologicalRing Y]
  [IsHuberRing Y] [T2Space Y]
  {S : Pair A} {T : Pair B} {U : Pair X} {W : Pair Y}
  {r : S.Hom T} {g : S.Hom U} {i : T.Hom W} {s : U.Hom W}

theorem tensor_of_pushout (H : IsCompletedPushout r g i s) (h : g.IsFiniteEtale) :
    letI := r.toRingHom.toAlgebra
    letI := g.toRingHom.toAlgebra
    letI := i.toRingHom.toAlgebra
    ∃ e : B ⊗[A] X ≃ₐ[B] Y, ∀ x, e (1 ⊗ₜ[A] x) = s.toRingHom x := by
  let _ := r.toRingHom.toAlgebra
  let _ := g.toRingHom.toAlgebra
  let _ := i.toRingHom.toAlgebra
  let _ := (i.comp r).toRingHom.toAlgebra
  have : IsScalarTower A B Y := IsScalarTower.of_algebraMap_eq' (Pair.Hom.toRingHom_comp i r)
  exact (pair_change rfl rfl rfl H h).2

end Helpers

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
  [IsHuberRing Z] [T2Space Z]
  {S : Pair A} {T : Pair B} {U : Pair C} {W : Pair D}
  {F : Pair X} {G : Pair Y} {K : Pair Z}
  {l : S.Hom T} {r : S.Hom U} {p : T.Hom W} {q : U.Hom W}
  {x : T.Hom F} {y : U.Hom G} {z : W.Hom K} {u : F.Hom K} {v : G.Hom K}

/-- Effective gluing of finite étale Huber pairs on a patching square.
The output is a complete stably uniform Tate pair. Its pullbacks to both
pieces are the specified pairs, and its ring is their equalizer. -/
theorem pair_glue (H : Patchable l.toRingHom r.toRingHom p.toRingHom q.toRingHom)
    (hx : x.IsFiniteEtale) (hy : y.IsFiniteEtale)
    (hu : IsCompletedPushout p x z u) (hv : IsCompletedPushout q y z v) :
    ∃ (R : Type) (_ : CommRing R) (_ : UniformSpace R) (_ : IsUniformAddGroup R)
      (_ : IsTopologicalRing R) (_ : IsTateRing R) (_ : CompleteSpace R) (_ : T2Space R)
      (_ : IsStablyUniform R) (V : Pair R) (a : S.Hom V) (b : V.Hom F) (c : V.Hom G),
      a.IsFiniteEtale ∧ IsCompletedPushout l a x b ∧ IsCompletedPushout r a y c ∧
      u.comp b = v.comp c ∧
      (∀ t t', b.toRingHom t = b.toRingHom t' → c.toRingHom t = c.toRingHom t' → t = t') ∧
      (∀ m n, u.toRingHom m = v.toRingHom n →
        ∃ t, b.toRingHom t = m ∧ c.toRingHom t = n) := by
  let _ := l.toRingHom.toAlgebra
  let _ := r.toRingHom.toAlgebra
  let _ := p.toRingHom.toAlgebra
  let _ := q.toRingHom.toAlgebra
  let _ := (p.toRingHom.comp l.toRingHom).toAlgebra
  let _ := x.toRingHom.toAlgebra
  let _ := y.toRingHom.toAlgebra
  let _ := z.toRingHom.toAlgebra
  let _ := (x.comp l).toRingHom.toAlgebra
  let _ := (y.comp r).toRingHom.toAlgebra
  have : IsScalarTower A B X := IsScalarTower.of_algebraMap_eq' (Pair.Hom.toRingHom_comp x l)
  have : IsScalarTower A C Y := IsScalarTower.of_algebraMap_eq' (Pair.Hom.toRingHom_comp y r)
  have : Module.Finite B X := hx.finite
  have : Module.Finite C Y := hy.finite
  have : Algebra.Etale B X := hx.etale
  have : Algebra.Etale C Y := hy.etale
  obtain ⟨hex, hm, h₁, h₂, hp⟩ := H
  have hu' : u.comp (x.comp l) = v.comp (y.comp r) := by
    have hbase : p.comp l = q.comp r := Pair.Hom.ext (by
      rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp]
      exact RingHom.ext hex.algebraMap_eq)
    rw [← Pair.Hom.comp_assoc, ← Pair.Hom.comp_assoc, ← hu.condition, ← hv.condition,
      Pair.Hom.comp_assoc, Pair.Hom.comp_assoc, hbase]
  have hcomm (a : A) : u.toRingHom (algebraMap A X a) = v.toRingHom (algebraMap A Y a) := by
    have h := congrArg Pair.Hom.toRingHom hu'
    rw [Pair.Hom.toRingHom_comp u, Pair.Hom.toRingHom_comp v] at h
    exact DFunLike.congr_fun h a
  obtain ⟨R, _, _, L, M, hfin, het, hL, hM, hc, hsep, hgl⟩ :=
    glue (A := A) (B := B) (C := C) (D := D) hex hp hm u.toRingHom v.toRingHom hcomm
      (tensor_of_pushout hu hx) (tensor_of_pushout hv hy)
  let _ := moduleTopology A R
  have : IsModuleTopology A R := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing A R
  let _ := IsTopologicalAddGroup.rightUniformSpace R
  have : IsUniformAddGroup R := isUniformAddGroup_of_addCommGroup
  have : IsTateRing R := IsTateRing.of_isModuleTopology (A := A)
  have : Module.Projective A R := projective A R
  obtain ⟨_, _⟩ := (isNaturallyComplete_iff (A := A) (M := R)).mp
    IsNaturallyComplete.of_projective
  have : IsStablyUniform R := ScottishNine.stablyUniform_finite_etale_complete (A := A)
  let V := S.finiteAlgebra R
  let a : S.Hom V := Pair.finiteAlgebra.algebraHom S R
  have ha : a.IsFiniteEtale := Pair.finiteAlgebra.isFiniteEtale_algebraHom S R
  have ha' : a.toRingHom = algebraMap A R := Pair.finiteAlgebra.algebraHom_toRingHom S R
  obtain ⟨b, hb⟩ := ha.exists_hom (x.comp l) L.toRingHom (by
    rw [ha']; exact RingHom.ext L.commutes)
  obtain ⟨c, hc'⟩ := ha.exists_hom (y.comp r) M.toRingHom (by
    rw [ha']; exact RingHom.ext M.commutes)
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, V, a, b, c, ha, ?_, ?_, ?_, ?_, ?_⟩
  · refine recover rfl ha' rfl hx ?_ (AlgEquiv.ofBijective _ hL) (fun t ↦ ?_)
    · apply Pair.Hom.ext
      rw [Pair.Hom.toRingHom_comp b, hb, ha']
      exact (RingHom.ext L.commutes).symm
    · rw [hb]; exact (extension_tmul L (1 : B) t).trans (one_smul B _)
  · refine recover rfl ha' rfl hy ?_ (AlgEquiv.ofBijective _ hM) (fun t ↦ ?_)
    · apply Pair.Hom.ext
      rw [Pair.Hom.toRingHom_comp c, hc', ha']
      exact (RingHom.ext M.commutes).symm
    · rw [hc']; exact (extension_tmul M (1 : C) t).trans (one_smul C _)
  · apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp, hb, hc']
    exact RingHom.ext hc
  · rw [hb, hc']; exact hsep
  · rw [hb, hc']; exact hgl

end ScottishEighteen.Patch
end
