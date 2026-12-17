module
public import LocalPerfectoid.Questions.Q18.PairRestriction

/-! # Finite étale adic towers over nonuniform bases -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.PairSite
open TauCeti TauCeti.Huber TauCeti.AdicSpace CategoryTheory AlgebraicGeometry Opposite
open Matrix FibreSite
open scoped Frames

variable {A : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsUniformAddGroup A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] (S : Pair A) (hS : SheafyStages S)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))]
    {p d : ℕ} [Fact p.Prime]
    (ρ : Aut (geometricFibre x) →* GL (Fin d) ℤ_[p])
    (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))

set_option maxHeartbeats 1400000

theorem onto_base (i : ℕ) :
    Function.Surjective ((realize S hS).obj (stage x ρ hc i)).hom.hom.base := by
  let τ := algebraic x ρ
  let hτ := entries x ρ hc
  let φ := Pair.finiteAlgebra.algebraHom S (Frames.Ring x τ hτ i)
  have hff : φ.toRingHom.FaithfullyFlat := by
    rw [show φ.toRingHom = _ from Pair.finiteAlgebra.algebraHom_toRingHom S (Frames.Ring x τ hτ i),
      RingHom.faithfullyFlat_algebraMap_iff]
    exact Frames.faithful_base x τ hτ i
  let e := ofPairHomeomorph S (baseSheaf S hS)
  let h := chartSheaf S hS (Frames.cover x τ hτ i)
  let e' := ofPairHomeomorph (Frames.pair x τ hτ S i) h
  change Function.Surjective (comapOfPair (baseSheaf S hS) h φ).hom.base
  intro y
  obtain ⟨z,hz⟩ :=
    (Pair.finiteAlgebra.isFiniteEtale_algebraHom S (Frames.Ring x τ hτ i)).surjective_spaComap hff (e y)
  refine ⟨e'.symm z,e.injective ?_⟩
  unfold e e'
  rw [ofPairHomeomorph_comapOfPair_apply,Homeomorph.apply_symm_apply]
  exact hz

theorem transition (i j : ℕ) (hij : i ≤ j) :
    AdicSpace.IsFiniteEtale ((realize S hS).map (project x ρ hc i j hij)).left ∧
    Function.Surjective ((realize S hS).map (project x ρ hc i j hij)).left.hom.base := by
  let τ := algebraic x ρ
  let hτ := entries x ρ hc
  let h := fun n ↦ chartSheaf S hS (Frames.cover x τ hτ n)
  let φ := Frames.pairMap x τ hτ S i j hij
  have ht : φ.IsFiniteEtale := Frames.pairMap_etale x τ hτ S i j hij
  change AdicSpace.IsFiniteEtale (comapOfPair (h i) (h j) φ) ∧
    Function.Surjective (comapOfPair (h i) (h j) φ).hom.base
  refine ⟨isFiniteEtale_comapOfPair _ _ _ ht,?_⟩
  have hff : φ.toRingHom.FaithfullyFlat := by
    unfold φ
    rw [Frames.pairMap_ring]
    exact (Frames.finite_etale x τ hτ i j hij).2.2
  let e := ofPairHomeomorph (Frames.pair x τ hτ S i) (h i)
  let e' := ofPairHomeomorph (Frames.pair x τ hτ S j) (h j)
  intro y
  obtain ⟨z,hz⟩ := ht.surjective_spaComap hff (e y)
  refine ⟨e'.symm z,e.injective ?_⟩
  unfold e e'
  rw [ofPairHomeomorph_comapOfPair_apply,Homeomorph.apply_symm_apply]
  exact hz

/-- A system on the small analytic site whose restriction has the required
finite fibres and epimorphic transitions. The representing property is tested
on finite étale pairs. All displayed maps of adic spaces are actual morphisms. -/
theorem analytic_tower (L : ℕ → Sheaf (smallSite (base S hS)) AddCommGrpCat.{0})
    (f : ∀ n, L (n+1) ⟶ L n)
    [∀ n, Epi ((restrictSheaves S hS x).map (f n))]
    (h : ∀ n, Nonempty (Frames.Vectors p d n ≃+
      Fibre (geometricFibre x) ((restrictSheaves S hS x).obj (L n)))) :
    ∃ (ρ : Aut (geometricFibre x) →* GL (Fin d) ℤ_[p])
      (hc : ∀ i j, Continuous fun g ↦ ρ g i j)
      (φ : ∀ n U, (U ⟶ stage x ρ hc n) ≃
        Frame (geometricFibre x) ((restrictSheaves S hS x).obj (L n)) p d n U),
      (∀ n (U V : Objects A) (u : V ⟶ U) (a : U ⟶ stage x ρ hc n),
        φ n V (u ≫ a) = restrictFrame u (φ n U a)) ∧
      (∀ n U (a : U ⟶ stage x ρ hc (n+1)) j,
        (φ n U (a ≫ project x ρ hc n (n+1) (Nat.le_succ _))).val j =
          (f n).hom.app (op ((inclusion S hS).obj U)) ((φ (n+1) U a).val j)) ∧
      (∀ i, AdicSpace.IsFiniteEtale ((realize S hS).obj (stage x ρ hc i)).hom ∧
        Function.Surjective ((realize S hS).obj (stage x ρ hc i)).hom.hom.base) ∧
      (∀ i j (hij : i ≤ j),
        AdicSpace.IsFiniteEtale ((realize S hS).map (project x ρ hc i j hij)).left ∧
        Function.Surjective ((realize S hS).map (project x ρ hc i j hij)).left.hom.base) ∧
      (∀ {π : A} (hπ : IsPseudoUniformizer π),
        let τ := algebraic x ρ
        let hτ := entries x ρ hc
        (Perfectoid.IsPerfectoidTateRing p (Frames.Total x τ hτ hπ) ↔
          TraceCriterion p (fun i ↦ ↥(Frames.Ring x τ hτ i)) (Frames.map x τ hτ)) ∧
        (Perfectoid.IsPerfectoidTateRing p (Frames.KernelTotal x τ hτ hπ) ↔
          TraceCriterion p (fun i ↦ ↥(Frames.Ring x τ hτ i)) (Frames.map x τ hτ))) := by
  obtain ⟨ρ,hc,φ,hφ,hf,ht⟩ := frame_tower x (fun n ↦ (restrictSheaves S hS x).obj (L n))
    (fun n ↦ (restrictSheaves S hS x).map (f n)) h
  exact ⟨ρ,hc,φ,hφ,hf,fun i ↦ ⟨finite S hS _,onto_base S hS x ρ hc i⟩,
    transition S hS x ρ hc,ht⟩

end ScottishEighteen.PairSite
end
