module
public import LocalPerfectoid.Questions.Q20.TowerCover

/-! # A geometric criterion for a solvable splitting equation -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function

open TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
variable {B : Type} [CommRing B] [Algebra A B]

/-- Each geometric specialization agrees with some label, for every
specialization of the auxiliary cover above the same base point. -/
def Labels (x : B) {I : Type} (D : TowerCover p A) (y : I → D.R) : Prop :=
  ∀ (K : Type) [Field K] (f : B →+* K) (g : D.R →+* K),
    f.comp (algebraMap A B) = g.comp (algebraMap A D.R) → ∃ i, f x = g (y i)

include hp in
theorem Split.labels {x : B} (h : Split (A := A) x) :
    ∃ (D : TowerCover p A) (n : ℕ) (y : Fin n → D.R), Labels x D y := by
  obtain ⟨G, _, _, _, R, _, _, _, _, _, n, y, F, hi, he, hF⟩ := h
  obtain ⟨D, ⟨ι⟩⟩ := TowerCover.receive (p := p) G hi
  refine ⟨D, n, fun i ↦ ι (y i), ?_⟩
  intro K _ f g hfg
  let φ := g.comp ι.toRingHom
  have hφ : f.comp (algebraMap A B) = φ.comp (algebraMap A R) := by
    rw [hfg]
    exact RingHom.ext fun a ↦ (congrArg g (ι.commutes a)).symm
  have hz := congrArg f he
  rw [aeval_def, hom_eval₂, hφ, ← eval₂_map, hF, map_zero] at hz
  change (eval₂RingHom φ (f x)) _ = 0 at hz
  rw [_root_.map_prod] at hz
  obtain ⟨i, _, h⟩ := Finset.prod_eq_zero_iff.mp hz
  change eval₂ φ (f x) (X - C (y i)) = 0 at h
  rw [eval₂_sub, eval₂_X, eval₂_C] at h
  exact ⟨i, sub_eq_zero.mp h⟩

omit [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A] in
theorem Labels.split [IsReduced B] {x : B} {I : Type} [Fintype I]
    {D : TowerCover p A} {y : I → D.R} (hy : Labels x D y) : Split (A := A) x := by
  classical
  choose F hF using fun i ↦ (mem_lifts _).mp
    (Algebra.IsInvariant.charpoly_mem_lifts A D.R D.G (y i))
  let e := Fintype.equivFin (I × D.G)
  let z := fun t : I × D.G ↦ t.2 • y t.1
  refine ⟨D.G, _, inferInstance, inferInstance, D.R, _, _, inferInstance, inferInstance,
    inferInstance, _, fun i ↦ z (e.symm i), ∏ i, F i, D.inj, ?_, ?_⟩
  · have := Algebra.IsInvariant.isIntegral A D.R D.G
    apply SwanAscent.faithful
    funext q
    have : q.val.IsPrime := q.property
    let K := AlgebraicClosure q.val.ResidueField
    let k := algebraMap q.val.ResidueField K
    let f := k.comp (algebraMap B q.val.ResidueField)
    obtain ⟨g, hg⟩ := (algebraMap A D.R).exists_ringHom_comp_eq_of_isIntegral
      (f.comp (algebraMap A B)) (fun _ ↦ Algebra.IsIntegral.isIntegral _)
      (by rw [(RingHom.injective_iff_ker_eq_bot _).mp D.inj]; exact bot_le)
    obtain ⟨i, hi⟩ := hy K f g hg.symm
    apply k.injective
    change f (aeval x (∏ i, F i)) = f 0
    rw [_root_.map_prod, _root_.map_prod, map_zero]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [aeval_def, hom_eval₂, ← hg, hi, ← eval₂_map, hF, eval₂_at_apply,
      MulSemiringAction.eval_charpoly, map_zero]
  · rw [Polynomial.map_prod]
    simp only [hF, MulSemiringAction.charpoly_eq]
    exact (Fintype.prod_prod_type (fun t : I × D.G ↦ X - C (z t))).symm.trans
      (Equiv.prod_comp e.symm (fun t ↦ X - C (z t))).symm

end ScottishTwenty.Solvable
end
