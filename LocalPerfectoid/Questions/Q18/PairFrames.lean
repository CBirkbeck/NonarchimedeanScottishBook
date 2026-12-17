module
public import LocalPerfectoid.Questions.Q18.PairSite

/-! # From finite étale sheaves to analytic towers without stable uniformity -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.PairSite

open TauCeti TauCeti.Huber CategoryTheory AlgebraicGeometry
open Matrix Opposite FibreSite
open scoped FintypeCatDiscrete Frames

variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))]
    {p d : ℕ} [Fact p.Prime]
    (ρ : Aut (geometricFibre x) →* GL (Fin d) ℤ_[p])
    (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))

def actionMaps (n : ℕ) (U : Objects A) :
    ((classification x).functor.obj U ⟶ Frames.action ρ hc n) ≃ Matrices ρ n U where
  toFun a := ⟨a.hom.hom, fun g u ↦ by
    have h := a.hom.comm g
    rw [classification_action] at h
    exact ConcreteCategory.congr_hom h u⟩
  invFun w := ObjectProperty.homMk (Action.Hom.mk (FintypeCat.homMk w.val) (fun g ↦ by
    rw [classification_action]
    apply FintypeCat.hom_ext
    exact w.property g))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Maps to the constructed stage expressed as equivariant families of
invertible matrices on the fibre. -/
def maps (n : ℕ) (U : Objects A) :
    (U ⟶ stage x ρ hc n) ≃ Matrices ρ n U :=
  ((classification x).fullyFaithfulFunctor.homEquiv).trans
    ((Iso.homCongr (Iso.refl _) (frame x ρ hc n)).trans (actionMaps x ρ hc n U))

theorem maps_apply (n : ℕ) (U : Objects A) (a : U ⟶ stage x ρ hc n)
    (u : (geometricFibre x).obj U) :
    (maps x ρ hc n U a).val u =
      ((classification x).functor.map a ≫ (frame x ρ hc n).hom).hom.hom u := by
  change ((𝟙 _ ≫ (classification x).functor.map a ≫ (frame x ρ hc n).hom).hom.hom u) = _
  rw [Category.id_comp]

theorem maps_post (i j : ℕ) (h : i ≤ j) (U : Objects A) (a : U ⟶ stage x ρ hc j)
    (u : (geometricFibre x).obj U) :
    (maps x ρ hc i U (a ≫ project x ρ hc i j h)).val u =
      Frames.project p d i j h ((maps x ρ hc j U a).val u) := by
  rw [maps_apply, Functor.map_comp, Category.assoc, frame_natural, ← Category.assoc, maps_apply]
  rfl

theorem classification_map {U V : Objects A} (f : V ⟶ U) :
    ((classification x).functor.map f).hom.hom = (geometricFibre x).map f := by
  change ((Frames.equiv x).functor.map f).hom.hom = _
  rfl

theorem maps_as (n : ℕ) (U : Objects A) (a : U ⟶ stage x ρ hc n) :
    maps x ρ hc n U a = actionMaps x ρ hc n U
      ((classification x).functor.map a ≫ (frame x ρ hc n).hom) := by
  change actionMaps x ρ hc n U (𝟙 _ ≫ _ ≫ _) = _
  rw [Category.id_comp]
  rfl

theorem actionMaps_pre (n : ℕ) {U V : Objects A} (f : V ⟶ U)
    (a : (classification x).functor.obj U ⟶ Frames.action ρ hc n)
    (v : (geometricFibre x).obj V) :
    (actionMaps x ρ hc n V ((classification x).functor.map f ≫ a)).val v =
      (actionMaps x ρ hc n U a).val ((geometricFibre x).map f v) := by
  exact congrArg (fun m : (geometricFibre x).obj V ⟶ (geometricFibre x).obj U ↦ a.hom.hom (m v))
    (classification_map x f)

theorem maps_pre (n : ℕ) {U V : Objects A} (f : V ⟶ U) (a : U ⟶ stage x ρ hc n)
    (v : (geometricFibre x).obj V) :
    (maps x ρ hc n V (f ≫ a)).val v =
      (maps x ρ hc n U a).val ((geometricFibre x).map f v) := by
  rw [maps_as, maps_as, Functor.map_comp, Category.assoc]
  exact actionMaps_pre x ρ hc n f _ v

variable [UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A]
    [IsTateRing A] [CompleteSpace A] [T2Space A]

/-- Finite free fibres and epimorphic transitions suffice. The frames
are represented on the finite étale pair site. Both completions can be
tested on the original rings, with no restriction on the image of p. -/
theorem frame_tower (L : ℕ → Sheaf (site x) AddCommGrpCat.{0})
    (f : ∀ n, L (n + 1) ⟶ L n) [∀ n, Epi (f n)]
    (h : ∀ n, Nonempty (Frames.Vectors p d n ≃+ Fibre (geometricFibre x) (L n))) :
    ∃ (ρ : Aut (geometricFibre x) →* GL (Fin d) ℤ_[p])
      (hc : ∀ i j, Continuous fun g ↦ ρ g i j)
      (φ : ∀ n U, (U ⟶ stage x ρ hc n) ≃ Frame (geometricFibre x) (L n) p d n U),
      (∀ n (U V : Objects A) (u : V ⟶ U) (a : U ⟶ stage x ρ hc n),
        φ n V (u ≫ a) = restrictFrame u (φ n U a)) ∧
      (∀ n U (a : U ⟶ stage x ρ hc (n + 1)) j,
        (φ n U (a ≫ project x ρ hc n (n + 1) (Nat.le_succ _))).val j =
          (f n).hom.app (op U) ((φ (n + 1) U a).val j)) ∧
      (∀ {π : A} (hπ : IsPseudoUniformizer π),
        let τ := algebraic x ρ
        let hτ := entries x ρ hc
        (Perfectoid.IsPerfectoidTateRing p (Frames.Total x τ hτ hπ) ↔
          TraceCriterion p (fun i ↦ ↥(Frames.Ring x τ hτ i)) (Frames.map x τ hτ)) ∧
        (Perfectoid.IsPerfectoidTateRing p (Frames.KernelTotal x τ hτ hπ) ↔
          TraceCriterion p (fun i ↦ ↥(Frames.Ring x τ hτ i)) (Frames.map x τ hτ))) := by
  obtain ⟨ρ, e, hc, he, hf⟩ := local_system (geometricFibre x) L f h
  refine ⟨ρ, hc, fun n U ↦ (maps x ρ hc n U).trans
    (frameEquiv (lifts x) (e n) (he n) U), ?_, ?_, ?_⟩
  · intro n U V u a
    exact restrict_frameEquiv (lifts x) (e n) (he n) u (maps x ρ hc n U a)
      (maps x ρ hc n V (u ≫ a)) (maps_pre x ρ hc n u a)
  · intro n U a j
    exact project_frameEquiv (lifts x) (e n) (he n) (f n) (e (n + 1)) (he (n + 1)) (hf n)
      (maps x ρ hc (n + 1) U a)
      (maps x ρ hc n U (a ≫ project x ρ hc n (n + 1) (Nat.le_succ _)))
      (maps_post x ρ hc n (n + 1) (Nat.le_succ _) U a) j
  · intro π hπ
    exact ⟨Frames.original_trace_iff x _ (entries x ρ hc) hπ,
      Frames.kernel_trace_iff x _ (entries x ρ hc) hπ⟩

end ScottishEighteen.PairSite
end
