module

public import LocalPerfectoid.Questions.Q18.OrbitComparison
public import LocalPerfectoid.Questions.Q18.QuotientReduction
public import LocalPerfectoid.Questions.Q18.LocalLifts

/-! # Connected monodromy towers of local systems on the small analytic étale site -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid

open TauCeti TauCeti.Huber CategoryTheory AlgebraicGeometry
open Matrix Opposite FibreSite Site

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A]
    (S : Pair A) {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))]
    {p d : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 350000

/-- The completed union for the connected covers defined by the kernels
of the successive reductions of the adic monodromy representation. -/
abbrev kernelCompletion (ρ : Aut (geometricFibre S x) →* GL (Fin d) ℤ_[p])
    (hc : ∀ i j, Continuous (fun g ↦ ρ g i j)) {π : A} (hπ : IsPseudoUniformizer π) :=
  Frames.OrbitTotal x (algebraic S x ρ) (entries S x ρ hc) S hπ

/-- Recover monodromy from a system of finite locally free levels, with
the actual sheaf cokernel condition. The kernel tower and the whole frame
tower have the same perfectoidness test. -/
theorem monodromy_tower (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n+1) ⟶ L n)
    (h : ∀ n, Site.FiniteLocal (L n) (Frames.Vectors p d n))
    (hq : ∀ n, IsReductionQuotient (f n) p n) :
    ∃ (ρ : Aut (geometricFibre S x) →* GL (Fin d) ℤ_[p])
      (hc : ∀ i j, Continuous fun g ↦ ρ g i j)
      (e : ∀ n, Frames.Vectors p d n ≃+ Fibre (geometricFibre S x) (onFinite x (L n)))
      (φ : ∀ n U, (U ⟶ (inclusion S).obj (stage S x ρ hc n)) ≃ FullFrame (L n) p d n U),
      (∀ n g v, transport (geometricFibre S x) (onFinite x (L n)).obj g (e n v) =
        e n (Frames.act (Frames.reduce p d n (ρ g)) v)) ∧
      (∀ n v, ontoMap (geometricFibre S x) ((restrictSheaves S x).map (f n)) (e (n+1) v) =
        e n (Frames.modMap p n ∘ v)) ∧
      (∀ n (U V : Etale S) (u : V ⟶ U) (a : U ⟶ (inclusion S).obj (stage S x ρ hc n)),
        φ n V (u ≫ a) = pullFrame u (φ n U a)) ∧
      (∀ n U (a : U ⟶ (inclusion S).obj (stage S x ρ hc (n+1))) j,
        (φ n U (a ≫ (inclusion S).map (project S x ρ hc n (n+1) (Nat.le_succ _)))).val j =
          (f n).hom.app (op U) ((φ (n+1) U a).val j)) ∧
      (∀ {π : A} (hπ : IsPseudoUniformizer π),
        (Perfectoid.IsPerfectoidTateRing p (kernelCompletion S x ρ hc hπ) ↔
          Perfectoid.IsPerfectoidTateRing p (completed S x ρ hc hπ)) ∧
        (Perfectoid.IsPerfectoidTateRing p (kernelCompletion S x ρ hc hπ) ↔
          TraceCriterion p (fun i ↦ ↥(algebra S x ρ hc i).obj)
            (Frames.map x (algebraic S x ρ) (entries S x ρ hc)))) := by
  have hl (n : ℕ) : HasLocalLifts (f n) := by
    have : Sheaf.IsLocallySurjective (f n) := (finite_epi_iff (h (n+1)) (h n) _).mp
      ((epi_iff_quotient (h (n+1)) (h n) _).mpr (hq n))
    exact hasLocalLifts (f n)
  have hs n := Site.split x (h n)
  have : ∀ n, Epi ((restrictSheaves S x).map (f n)) :=
    fun n ↦ epi_restrict x (f n) (hl n) (hs (n+1)) (hs n)
  let K := fun n ↦ onFinite x (L n)
  obtain ⟨ρ,e,hc,he,hf⟩ := local_system (geometricFibre S x) K
    (fun n ↦ (restrictSheaves S x).map (f n)) (fun n ↦ fibre_finite x (hs n))
  let φ := fun n ↦ represent S x ρ hc (K n) (e n) (he n)
  have nat := fun n (U V : Covers S) ↦ represent_pre S x ρ hc (K n) (e n) (he n)
    (U := U) (V := V)
  have proj := fun n ↦ represent_post S x ρ hc (K n) (e n) (he n) (K (n+1))
    ((restrictSheaves S x).map (f n)) (e (n+1)) (he (n+1)) (hf n)
  let D n := algebra S x ρ hc n
  let w n := universalFrame x (C := D n) (h n) (φ n)
  refine ⟨ρ,hc,e,fun n ↦ fullEquiv x (C := D n) (h n) (φ n) (nat n),he,hf,?_,?_,?_⟩
  · intro n U V u a
    refine Subtype.ext (funext fun j ↦ ?_)
    change (L n).obj.map (u ≫ a).op ((w n).val j) =
      (L n).obj.map u.op ((L n).obj.map a.op ((w n).val j))
    rw [op_comp,Functor.map_comp,AddCommGrpCat.comp_apply]
  · intro n U a j
    let r := project S x ρ hc n (n+1) (Nat.le_succ _)
    have hnat := nat n _ _ r (𝟙 _)
    rw [Category.comp_id] at hnat
    have hf := proj n _ (𝟙 _) j
    rw [Category.id_comp,hnat] at hf
    have he : (L n).obj.map ((inclusion S).map r).op ((w n).val j) =
        (f n).hom.app (op ((inclusion S).obj (stage S x ρ hc (n+1)))) ((w (n+1)).val j) := hf
    change (L n).obj.map (a ≫ (inclusion S).map r).op ((w n).val j) =
      (f n).hom.app (op U) ((L (n+1)).obj.map a.op ((w (n+1)).val j))
    rw [op_comp,Functor.map_comp,AddCommGrpCat.comp_apply,he,
      ← AddCommGrpCat.comp_apply,← (f n).hom.naturality,AddCommGrpCat.comp_apply]
  · intro π hπ
    exact ⟨Frames.orbit_perfectoid_iff_frames x _ (entries S x ρ hc) S hπ,
      Frames.orbit_trace_iff x _ (entries S x ρ hc) S hπ⟩

end ScottishEighteen.Affinoid
end
