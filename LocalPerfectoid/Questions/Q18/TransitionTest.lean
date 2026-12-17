module
public import LocalPerfectoid.Questions.Q18.SmallQuotient
public import LocalPerfectoid.Questions.Q18.Arbitrary
public import LocalPerfectoid.Questions.Q18.AnyPrime

/-! # Equivalent intrinsic hypotheses for the frame tower -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Affinoid
open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open Site Successive Frames

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]
    {L K : AbSheaf (S := S)} {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Finite M] [Finite N]

/-- Categorical epimorphisms between finite locally constant abelian sheaves
are precisely locally surjective maps, also in the small-valued category. -/
theorem finite_epi_iff (h : FiniteLocal L M) (h' : FiniteLocal K N)
    (f : L ⟶ K) : Epi f ↔ Sheaf.IsLocallySurjective f := by
  refine ⟨fun _ ↦ Site.Quot.epi_surjective h h' f, fun hf ↦ ?_⟩
  constructor
  intro G u v he
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro z
  have hc := Presheaf.imageSieve_mem (etaleSite S) f.hom z
  apply ((forget_sheaf G) _ hc).isSeparatedFor.ext
  rintro V a ⟨t, ht⟩
  change G.obj.map a.op (u.hom.app U z) = G.obj.map a.op (v.hom.app U z)
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← ht]
  exact ConcreteCategory.congr_hom (congrArg (fun k ↦ k.hom.app (op V)) he) t

variable {p d n : ℕ} [Fact p.Prime]

theorem lifts_iff_epi (h : FiniteLocal L (Vectors p d (n + 1)))
    (h' : FiniteLocal K (Vectors p d n)) (f : L ⟶ K) :
    HasLocalLifts f ↔ Epi f :=
  (lifts_iff_locallySurjective h h' f).trans (finite_epi_iff h h' f).symm

/-- No separate exactness hypothesis is needed when the local system is
presented by simultaneous local coefficient reductions. Conversely it is
enough that the levels separately be locally free with epimorphic transitions. -/
theorem reductions_iff (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n + 1) ⟶ L n) :
    (∀ n, LocalReduction (f n) p d n) ↔
      (∀ n, FiniteLocal (L n) (Vectors p d n)) ∧ (∀ n, Epi (f n)) := by
  constructor
  · intro h
    have he (n : ℕ) : FiniteLocal (L n) (Vectors p d n) := by
      intro x
      obtain ⟨Y, y, hy, _, g, -⟩ := h n x
      exact ⟨Y, y, hy, ⟨g⟩⟩
    exact ⟨he, fun n ↦ (finite_epi_iff (he (n + 1)) (he n) (f n)).mpr (h n).surjective⟩
  · rintro ⟨h, he⟩ n
    exact (lifts_iff_reduction (h (n + 1)) (h n) (f n)).mp
      ((lifts_iff_epi (h (n + 1)) (h n) (f n)).mpr (he n))

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

variable (S)

/-- The full analytic frame tower and trace test from local coefficient reduction. -/
theorem reduction_frame_tower (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n + 1) ⟶ L n)
    (h : ∀ n, LocalReduction (f n) p d n) :
    ∃ (B : ℕ → CommAlgCat.FiniteEtale.{0} R) (t : ∀ n, B n ⟶ B (n + 1))
      (hs : ∀ n, Function.Surjective (adicMap S (t n)).left.hom.base)
      (φ : ∀ n U, (U ⟶ obj (standard S (B n))) ≃ FullFrame (L n) p d n U),
      (∀ n (U V : Etale S) (u : V ⟶ U) (a : U ⟶ obj (standard S (B n))),
        φ n V (u ≫ a) = pullFrame u (φ n U a)) ∧
      (∀ n U (a : U ⟶ obj (standard S (B (n + 1)))) j,
        (φ n U (a ≫ transition t S n (n + 1) (Nat.le_succ _))).val j =
          (f n).hom.app (op U) ((φ (n + 1) U a).val j)) ∧
      (∀ n, AdicSpace.IsFiniteEtale (Affinoid.adic S (B n)).hom ∧
        Function.Surjective (Affinoid.adic S (B n)).hom.hom.base) ∧
      (∀ i j (hij : i ≤ j), AdicSpace.IsFiniteEtale (Site.adic (transition t S i j hij)) ∧
        Function.Surjective (base (transition t S i j hij))) ∧
      (∀ {π : R} (hπ : IsPseudoUniformizer π),
        Perfectoid.IsPerfectoidTateRing p (Total t S hs hπ) ↔
          TraceCriterion p (fun i ↦ ↥(B i).obj) (ringMap t)) := by

  obtain ⟨he, hf⟩ := (reductions_iff L f).mp h
  exact arbitrary_frame_tower S L f
    (fun n ↦ (lifts_iff_epi (he (n + 1)) (he n) (f n)).mpr (hf n)) he

end ScottishEighteen.Affinoid
end
