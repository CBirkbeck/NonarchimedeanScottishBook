module

public import LocalPerfectoid.Questions.Q40.OrbitPaths
public import LocalPerfectoid.Questions.Q40.InvariantDensity
public import LocalPerfectoid.Questions.Q03.InvariantFixed
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Invariant.Quotient

/-! # Affinoid perfectoid limits under finite groups

The two assertions for tilde-limits descend simultaneously to invariant
Huber pairs, including the topology on higher-rank valuations. We use
Tau Ceti's invariant spectrum theorem and the fixed ring theorem of Question 3.
-/

@[expose] public section
noncomputable section
namespace ScottishForty.Orbits
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
open ScottishTwentyFive.Eventual.Rigid

variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    {B : Type} [CommRing B] [UniformSpace B] [IsTopologicalRing B] [IsTateRing B]
    (G : Type) [Group G] [Fintype G]
    [∀ i, MulSemiringAction G (A i)] [∀ i, ContinuousConstSMul G (A i)]
    [MulSemiringAction G B] [ContinuousConstSMul G B]
    (P : ∀ i, Pair (A i)) (Q : Pair B)
    [∀ i, IsInvariantSubring G (P i).plus] [IsInvariantSubring G Q.plus]
    (σ : ∀ i j : ℕ, i ≤ j → (P i).Hom (P j))
    (hσ : ∀ i j h (g : G) a, (σ i j h).toRingHom (g • a) = g • (σ i j h).toRingHom a)
    (f : ∀ i, (P i).Hom Q)
    (hf : ∀ i (g : G) a, (f i).toRingHom (g • a) = g • (f i).toRingHom a)

omit [∀ i, IsInvariantSubring G (P i).plus] in
private theorem natural {C : Type} [CommRing C] [TopologicalSpace C]
    [IsTopologicalRing C] [IsTateRing C] [MulSemiringAction G C] [ContinuousConstSMul G C]
    {S : Pair C} [IsInvariantSubring G S.plus]
    {n : ℕ} (u : (P n).Hom S)
    (hu : ∀ (g : G) a, u.toRingHom (g • a) = g • u.toRingHom a) (x : spa S.plus) :
    (invariantPair.inclusion G (P n)).spaComap (u.spaComap x) =
      (invariantPair.map G u hu).spaComap ((invariantPair.inclusion G S).spaComap x) := by
  have h := congrArg (fun v ↦ Pair.Hom.spaComap v x) (invariantPair.inclusion_comp_map (G := G) u hu)
  rw [Pair.Hom.spaComap_comp,Pair.Hom.spaComap_comp] at h
  exact h.symm

/-- No condition on the group order is needed for the inverse limit of spectra. -/
theorem spectrum
    (hid : ∀ i, σ i i le_rfl = Pair.Hom.id (P i))
    (hc : ∀ i j (h : i ≤ j), σ i (j+1) (Nat.le_succ_of_le h) =
      (σ j (j+1) (Nat.le_succ _)).comp (σ i j h))
    (e : spa Q.plus ≃ₜ CompatibleFamily (fun i j h ↦ (σ i j h).spaComap))
    (he : ∀ x i, (e x).val i = (f i).spaComap x) :
    ∃ d : spa (invariantPair G Q).plus ≃ₜ CompatibleFamily
      (fun i j h ↦ (invariantPair.map G (σ i j h) (hσ i j h)).spaComap),
      ∀ x i, (d x).val i = (invariantPair.map G (f i) (hf i)).spaComap x := by
  refine descent (fun i j h ↦ (σ i j h).spaComap)
    (fun i j h ↦ (invariantPair.map G (σ i j h) (hσ i j h)).spaComap) G
    (fun i ↦ (invariantPair.inclusion G (P i)).spaComap)
    (fun i _ _ ↦ invariantPair.spaComap_inclusion_eq_spaComap_inclusion_iff_mem_orbit G (P i))
    e ?_ (invariantPair.inclusion G Q).spaComap
    (invariantPair.isOpenQuotientMap_spaComap_inclusion G Q)
    (fun _ _ ↦ invariantPair.spaComap_inclusion_eq_spaComap_inclusion_iff_mem_orbit G Q)
    (fun i ↦ invariantPair.isOpenQuotientMap_spaComap_inclusion G (P i))
    (fun i j h ↦ (σ i j h).continuous_spaComap) ?_ ?_
    (fun i j h ↦ (σ i j h).spaComap_smul (hσ i j h))
    (fun i j h ↦ natural G P (σ i j h) (hσ i j h))
    (fun i ↦ (invariantPair.map G (f i) (hf i)).spaComap) ?_
  · intro g x i
    rw [he,he]
    exact (f i).spaComap_smul (hf i) g x
  · intro i x
    rw [hid,Pair.Hom.spaComap_id]
    rfl
  · intro i j h x
    rw [hc _ _ h,Pair.Hom.spaComap_comp]
    rfl
  · intro x i
    rw [he]
    exact (natural G P (f i) (hf i) x).symm

/-- Affine descent of perfectoidness, density and the actual inverse limit
homeomorphism. In mixed characteristic the order is a unit even for wild actions. -/
theorem invariant_limit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B]
    (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p B]
    (hu : IsUnit (Fintype.card G : B))
    (hid : ∀ i, σ i i le_rfl = Pair.Hom.id (P i))
    (hc : ∀ i j (h : i ≤ j), σ i (j+1) (Nat.le_succ_of_le h) =
      (σ j (j+1) (Nat.le_succ _)).comp (σ i j h))
    (hd : Dense (⋃ i, Set.range (f i).toRingHom))
    (e : spa Q.plus ≃ₜ CompatibleFamily (fun i j h ↦ (σ i j h).spaComap))
    (he : ∀ x i, (e x).val i = (f i).spaComap x) :
    IsPerfectoidTateRing p (FixedPoints.subring B G) ∧
    Dense (⋃ i, Set.range (invariantPair.map G (f i) (hf i)).toRingHom) ∧
    ∃ d : spa (invariantPair G Q).plus ≃ₜ CompatibleFamily
      (fun i j h ↦ (invariantPair.map G (σ i j h) (hσ i j h)).spaComap),
      ∀ x i, (d x).val i = (invariantPair.map G (f i) (hf i)).spaComap x :=
  ⟨LocalPerfectoid.ScottishBook.problem3 G p,
    dense G f hf hd (trace_one G hu),spectrum G P Q σ hσ f hf hid hc e he⟩

end ScottishForty.Orbits
end
