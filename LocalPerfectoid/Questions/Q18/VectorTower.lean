module

public import LocalPerfectoid.Questions.Q18.VectorLevels

/-! # The finite étale tower parameterizing all vectors -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open Site Successive

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] (S : Pair R)
    [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] {p : ℕ} [Fact p.Prime]
attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

/-- The zero section makes every representing cover of the base surjective. -/
theorem vector_surjective {L : AbSheaf (S := S)} {B : CommAlgCat.FiniteEtale.{0} R}
    (e : ∀ U, (U ⟶ obj (standard S B)) ≃ Sections L U) :
    Function.Surjective (Affinoid.adic S B).hom.hom.base := by
  intro x
  let U := object (idEtale S)
  let a := (e U).symm 0
  refine ⟨base a x, ?_⟩
  exact (PreAdicSpace.comp_base_apply _ _ _).symm.trans
    (congrArg (fun g ↦ g.hom.base x) (Over.w a.hom))

/-- The maps to every level over every object of the small analytic étale
site are precisely sections of the corresponding coefficient sheaf. -/
theorem vector_tower (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n + 1) ⟶ L n)
    (h : CofinalFree L p) (hq : ∀ n, IsReductionQuotient (f n) p n) :
    ∃ (B : ℕ → CommAlgCat.FiniteEtale.{0} R) (t : ∀ n, B n ⟶ B (n + 1))
      (_ : ∀ n, Function.Surjective (adicMap S (t n)).left.hom.base)
      (φ : ∀ n U, (U ⟶ obj (standard S (B n))) ≃ Sections (L n) U),
      (∀ n (U V : Etale S) (u : V ⟶ U) (a : U ⟶ obj (standard S (B n))),
        φ n V (u ≫ a) = (L n).obj.map u.op (φ n U a)) ∧
      (∀ n U (a : U ⟶ obj (standard S (B (n + 1)))),
        φ n U (a ≫ transition t S n (n + 1) (Nat.le_succ _)) =
          (f n).hom.app (op U) (φ (n + 1) U a)) ∧
      (∀ n, AdicSpace.IsFiniteEtale (Affinoid.adic S (B n)).hom ∧
        Function.Surjective (Affinoid.adic S (B n)).hom.hom.base) ∧
      (∀ i j (hij : i ≤ j), AdicSpace.IsFiniteEtale (Site.adic (transition t S i j hij)) ∧
        Function.Surjective (base (transition t S i j hij))) := by
  have hr := variable_reduction_of_quotient L f h hq
  choose B w hw using fun n ↦ vector_standard (hr n).free
  choose t hs ht using fun n ↦ vector_arrow (f n) (hr n)
    (w (n + 1)) (hw (n + 1)) (w n) (hw n)
  let φ (n : ℕ) (U : Etale S) :
      (U ⟶ obj (standard S (B n))) ≃ Sections (L n) U :=
    Equiv.ofBijective (fun a ↦ (L n).obj.map a.op (w n))
      ⟨fun _ b he ↦ (hw n U ((L n).obj.map b.op (w n))).unique he rfl,
        fun q ↦ (hw n U q).exists⟩
  refine ⟨B, t, hs, φ, ?_, ?_, fun n ↦ ⟨Affinoid.etale S _, vector_surjective S (φ n)⟩,
    fun i j hij ↦ ⟨finite t S i j hij, onto t S hs i j hij⟩⟩
  · intro n U V u a
    change (L n).obj.map (u ≫ a).op (w n) = (L n).obj.map u.op ((L n).obj.map a.op (w n))
    rw [op_comp, Functor.map_comp, AddCommGrpCat.comp_apply]
  · intro n U a
    change (L n).obj.map (a ≫ transition t S n (n + 1) (Nat.le_succ _)).op (w n) =
      (f n).hom.app _ ((L (n + 1)).obj.map a.op (w (n + 1)))
    unfold transition
    rw [seq_step, op_comp, Functor.map_comp, AddCommGrpCat.comp_apply, ht,
      ← AddCommGrpCat.comp_apply, ← (f n).hom.naturality, AddCommGrpCat.comp_apply]

end ScottishEighteen.Affinoid
end
