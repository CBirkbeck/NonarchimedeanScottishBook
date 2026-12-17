module
public import LocalPerfectoid.Questions.Q18.FullSystem

/-! # Analytic realization from successive maps of finite étale algebras -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid.Successive

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace Topology
open Site Patch

variable {R : Type} [CommRing R] {B : ℕ → CommAlgCat.FiniteEtale.{0} R}
    (f : ∀ n, B n ⟶ B (n + 1))

def seq (i j : ℕ) (h : i ≤ j) : B i ⟶ B j :=
  Nat.leRec (motive := fun k _ ↦ B i ⟶ B k) (𝟙 _) (fun {k} _ u ↦ u ≫ f k) h

theorem seq_id (i : ℕ) : seq f i i le_rfl = 𝟙 _ := Nat.leRec_self _ _

theorem seq_succ {i j : ℕ} (h : i ≤ j) :
    seq f i (j + 1) (Nat.le_succ_of_le h) = seq f i j h ≫ f j :=
  Nat.leRec_succ _ _ h

theorem seq_step (i : ℕ) : seq f i (i + 1) (Nat.le_succ _) = f i := by
  rw [seq_succ f (le_refl _), seq_id, Category.id_comp]

theorem seq_comp {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    seq f i k (h.trans h') = seq f i j h ≫ seq f j k h' := by
  induction h' with
  | refl => rw [seq_id, Category.comp_id]
  | step he ih => rw [seq_succ f (h.trans he), ih, seq_succ f he, Category.assoc]

def ringMap (i j : ℕ) (h : i ≤ j) : (B i).obj →+* (B j).obj :=
  (seq f i j h).hom.hom.toRingHom

instance system : DirectedSystem (fun i ↦ ↥(B i).obj) (ringMap f · · ·) where
  map_self i a := by unfold ringMap; rw [seq_id]; rfl
  map_map i j k h h' a := by unfold ringMap; rw [seq_comp f h h']; rfl

variable [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R]
    [CompleteSpace R] [T2Space R] [IsStablyUniform R] (S : Pair R)
attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

abbrev transition (i j : ℕ) (h : i ≤ j) : obj (standard S (B j)) ⟶ obj (standard S (B i)) :=
  Site.lift ((equivalence S).functor.map (seq f i j h).op)

theorem finite (i j : ℕ) (h : i ≤ j) : AdicSpace.IsFiniteEtale (Site.adic (transition f S i j h)) :=
  isFiniteEtale_comapOfPair _ _ _ (lift_etale S _)

variable (hs : ∀ n, Function.Surjective (adicMap S (f n)).left.hom.base)

include hs in
theorem onto (i j : ℕ) (h : i ≤ j) : Function.Surjective (base (transition f S i j h)) := by
  induction h with
  | refl =>
    unfold transition
    rw [seq_id, op_id, CategoryTheory.Functor.map_id]
    exact fun x ↦ ⟨x, PreAdicSpace.id_base_apply _ _⟩
  | step h ih =>
    unfold transition
    rw [seq_succ f h, op_comp, Functor.map_comp]
    intro x
    obtain ⟨y, rfl⟩ := ih x
    obtain ⟨z, rfl⟩ := hs _ y
    exact ⟨z, PreAdicSpace.comp_base_apply _ _ _⟩

omit [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] [IsStablyUniform R] in
theorem pairMap_ring (i j : ℕ) (h : i ≤ j) :
    (Affinoid.lift S (seq f i j h)).toRingHom = ringMap f i j h :=
  Pair.finiteAlgebra.lift_toRingHom _ _ _

include hs in
theorem faithfully_flat (i j : ℕ) (h : i ≤ j) : (ringMap f i j h).FaithfullyFlat := by
  rw [← pairMap_ring f S]
  exact (Chart.finite_surjective (S := chart S (B i)) (T := chart S (B j))
    (s := Affinoid.lift S (seq f i j h)) (lift_etale S _)).mp (onto f S hs i j h)

include hs in
theorem embedding (i j : ℕ) (h : i ≤ j) : IsEmbedding (ringMap f i j h) := by
  let g := ringMap f i j h
  let := g.toAlgebra
  have hh := lift_etale S (seq f i j h)
  have hf := hh.finite
  have he := hh.etale
  have hm := hh.isModuleTopology
  rw [pairMap_ring] at hf he hm
  have : Module.Finite (B i).obj (B j).obj := hf
  have : Algebra.Etale (B i).obj (B j).obj := he
  have : IsModuleTopology (B i).obj (B j).obj := hm
  have : Module.FaithfullyFlat (B i).obj (B j).obj :=
    RingHom.faithfullyFlat_algebraMap_iff.mp (faithfully_flat f S hs i j h)
  have : Module.FinitePresentation (B i).obj (B j).obj :=
    Module.FinitePresentation.of_finite_of_finitePresentation _ _
  have : Module.Projective (B i).obj (B j).obj := Module.Flat.projective_of_finitePresentation
  obtain ⟨r, hr⟩ := ScottishNine.linear_splitting (B i).obj (B j).obj
  have hl : Function.LeftInverse r g := by
    intro a
    change r (algebraMap (B i).obj (B j).obj a) = a
    rw [← mul_one (algebraMap _ _ a), ← Algebra.smul_def, r.map_smul, hr, smul_eq_mul, mul_one]
  exact IsEmbedding.of_leftInverse hl (IsModuleTopology.continuous_of_linearMap r)
    (continuous_algebraMap (B i).obj (B j).obj)

end ScottishEighteen.Affinoid.Successive
end
