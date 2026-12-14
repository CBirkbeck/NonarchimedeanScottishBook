module

public import LocalPerfectoid.Shared.AdicFibreResults
public import LocalPerfectoid.Questions.Q34.ReducedFibres
public import TauCeti.RingTheory.Huber.OpenMapping
public import TauCeti.RingTheory.Huber.TensorProduct.Finite.Algebra
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# The positive finite case of Scottish Book 34

Over a maximal support, the algebraic quotient injects into the completed
fibre. The key points are the open mapping theorem for finite modules over a
complete Tate ring and completeness of a finite-dimensional algebra over a
complete valued field. This upgrades the algebraic reduced-fibre criterion
to a test on the actual completed fibres.
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook
noncomputable section
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
  LocalPerfectoid.Fibres TensorProduct
set_option maxHeartbeats 1000000

section Algebra
variable {A B H : Type*} [CommRing A] [CommRing B] [Field H] [Algebra A B] [Algebra A H]

private theorem apply_tmul_one {D : Type*} [CommRing D] [Algebra A D]
    (l : H →ₐ[A] D) (r : B →ₐ[A] D) {b : B} (hb : (1 : H) ⊗ₜ[A] b = 0) : r b = 0 := by
  have hz := congrArg (Algebra.TensorProduct.lift l r (fun _ _ => Commute.all ..)) hb
  rwa [Algebra.TensorProduct.lift_tmul,map_one,one_mul,map_zero] at hz

theorem mem_fibre_of_tmul_zero (m : Ideal A) [m.IsMaximal]
    (hm : RingHom.ker (algebraMap A H) = m) {b : B}
    (hb : (1 : H) ⊗ₜ[A] b = 0) : b ∈ m.map (algebraMap A B) := by
  let I := m.map (algebraMap A B)
  let k := A ⧸ m
  let _ : Field k := Ideal.Quotient.field _
  let j := Ideal.Quotient.lift m (algebraMap A H) (fun x hx =>
    RingHom.mem_ker.mp (hm.symm ▸ hx))
  let _ : Algebra k H := j.toAlgebra
  let _ : Algebra k (B ⧸ I) :=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.le_comap_map : m ≤ Ideal.comap (algebraMap A B) I)
  let D := H ⊗[k] (B ⧸ I)
  let l : H →ₐ[k] D := Algebra.TensorProduct.includeLeft
  let r : (B ⧸ I) →ₐ[k] D := Algebra.TensorProduct.includeRight
  let _ : Algebra A D := ((algebraMap k D).comp (Ideal.Quotient.mk m)).toAlgebra
  let l' : H →ₐ[A] D :=
    { toRingHom := l.toRingHom
      commutes' := fun a => l.commutes (Ideal.Quotient.mk m a) }
  let r' : B →ₐ[A] D :=
    { toRingHom := r.toRingHom.comp (Ideal.Quotient.mk I)
      commutes' := fun a => r.commutes (Ideal.Quotient.mk m a) }
  have hz := apply_tmul_one l' r' hb
  change r (Ideal.Quotient.mk I b) = 0 at hz
  have hi : Function.Injective r :=
    Algebra.TensorProduct.includeRight_injective (algebraMap k H).injective
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hi (hz.trans (map_zero r).symm))

end Algebra

section Comparison
variable {A B H : Type} [CommRing A] [CommRing B] [Field H]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    [UniformSpace H] [IsUniformAddGroup H] [IsTopologicalRing H] [IsTateRing H]
    [CompleteSpace H] [T2Space H] [Algebra A B] [Algebra A H]
    [Module.Finite A B] [IsAdicHom (algebraMap A H)] [IsAdicHom (algebraMap A B)]

omit [T2Space A] in
theorem finite_toCompletion_bijective :
    Function.Bijective (CompletedTensor.toCompletion A H B) := by
  have : (uniformity B).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have := continuousSMul_of_algebraMap A B
    (IsAdicHom.continuous (inferInstance : IsAdicHom (algebraMap A B)))
  have := IsTateRing.isModuleTopology (A := A) (M := B)
  exact CompletedTensor.toCompletion_bijective_of_isNaturallyComplete A H B
    IsNaturallyComplete.of_projective

omit [T2Space A] in
theorem reduced_finite_quotient_of_pushout {P : Pair A} {Q : Pair B} {S : Pair H}
    {E : Type} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
    [IsHuberRing E] [IsReduced E] {W : Pair E}
    {u : Pair.Hom P Q} {f : Pair.Hom P S} {a : Pair.Hom Q W} {j : Pair.Hom S W}
    (hu : u.toRingHom = algebraMap A B) (hf : f.toRingHom = algebraMap A H)
    (hpush : IsCompletedPushout u f a j) (m : Ideal A) [m.IsMaximal]
    (hm : RingHom.ker (algebraMap A H) = m) :
    IsReduced (B ⧸ m.map (algebraMap A B)) := by
  have he : a.toRingHom.comp (algebraMap A B) = j.toRingHom.comp (algebraMap A H) := by
    simpa only [Pair.Hom.toRingHom_comp,hu,hf] using congrArg Pair.Hom.toRingHom hpush.condition
  have hi : m.map (algebraMap A B) ≤ RingHom.ker a.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    have hx' := RingHom.mem_ker.mp (show x ∈ RingHom.ker (algebraMap A H) by rwa [hm])
    exact RingHom.mem_ker.mpr ((RingHom.congr_fun he x).trans (by rw [RingHom.comp_apply,hx',map_zero]))
  let l := Ideal.Quotient.lift _ a.toRingHom (fun _ hx => RingHom.mem_ker.mp (hi hx))
  have eq := (Pair.completedTensor.inl_comp hf hu).symm
  let d := hpush.desc (Pair.completedTensor.inr A S Q) (Pair.completedTensor.inl A S Q) eq
  have ha : d.toRingHom.comp a.toRingHom = CompletedTensor.inr A H B := by
    simpa only [d,Pair.Hom.toRingHom_comp,Pair.completedTensor.toRingHom_inr] using
      congrArg Pair.Hom.toRingHom (hpush.desc_comp_left _ _ eq)
  apply isReduced_of_injective l
  refine (injective_iff_map_eq_zero l).mpr fun z hz => ?_
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective z
  change a.toRingHom b = 0 at hz
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply mem_fibre_of_tmul_zero m hm
  apply (finite_toCompletion_bijective (A := A) (H := H) (B := B)).injective
  rw [CompletedTensor.toCompletion_tmul,map_one,one_mul,←ha,RingHom.comp_apply,hz,map_zero,map_zero]

end Comparison

section Result

variable {A B : Type} [CommRing A] [CommRing B]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    {P : Pair A} {Q : Pair B}

/-- Only the completed fibres over maximal supports are tested. -/
def ReducedCompletedFibres (u : Pair.Hom P Q) : Prop :=
  ∀ x : spa P.plus, x.val.supp.IsMaximal →
    letI := (isAnalyticPoint_of_isTateRing x.val).isTateRing_residueFieldCompletion
      ((mem_spa_iff _ _).mp x.property).1
    ∃ (E : Type) (_ : CommRing E) (_ : TopologicalSpace E)
      (_ : IsTopologicalRing E) (_ : IsHuberRing E) (W : Pair E) (a : Pair.Hom Q W)
      (j : Pair.Hom (residueFieldCompletionPair x.val) W),
      IsCompletedPushout u (residueFieldCompletionHom P x) a j ∧ IsReduced E

variable (p : ℕ) [Fact p.Prime] (u : Pair.Hom P Q)

omit [Fact p.Prime] [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] [IsUniformAddGroup B]
  [CompleteSpace B] [T2Space B] in
theorem reduced_completed_of_perfect_fibres (h : PerfectFibres p u) :
    ReducedCompletedFibres u := by
  intro x _
  let _ := (isAnalyticPoint_of_isTateRing x.val).isTateRing_residueFieldCompletion
    ((mem_spa_iff _ _).mp x.property).1
  obtain ⟨E,_,_,_,_,_,_,_,W,a,j,hpush,hperf,_⟩ := h x
  have := IsPerfectoidTateRing.isUniform (p := p) (R := E)
  exact ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,W,a,j,hpush,IsUniform.isReduced⟩

variable [CharP A p] [CharP B p] [IsPerfectoidTateRing p A]

theorem perfect_fibres_of_perfectoid [IsPerfectoidTateRing p B] : PerfectFibres p u := by
  have := IsPerfectoidTateRing.perfectRing (p := p) (R := A)
  have := IsPerfectoidTateRing.perfectRing (p := p) (R := B)
  intro x
  let _ := (isAnalyticPoint_of_isTateRing x.val).isTateRing_residueFieldCompletion
    ((mem_spa_iff _ _).mp x.property).1
  let _ := charP_of_map p (residueFieldCompletionMap x.val)
  let _ := perfect_residue_field p x.val
  let f := residueFieldCompletionHom P x
  have := IsAdicHom.of_isTateRing u.continuous_toRingHom
  have := IsAdicHom.of_isTateRing f.continuous_toRingHom
  obtain ⟨E,_,_,_,_,_,_,_,W,a,j,hpush,_⟩ := exists_isCompletedPushout u f
  have := IsTateRing.of_continuous j.continuous_toRingHom
  have hpE : PerfectRing E p := perfect_pushout hpush
    (hasRoot_of_factor p a (RingHom.id _) continuous_id _ a.continuous_toRingHom
      (RingHom.comp_id _))
    (hasRoot_of_factor p j (RingHom.id _) continuous_id _ j.continuous_toRingHom
      (RingHom.comp_id _))
  have hp0 : (p : E) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg a.toRingHom (CharP.cast_eq_zero B p)
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, W,a,j,hpush,?_,
    (isSheafyRing_of_perfectRing hp0).isSheafyForEveryPresentation W.isRingOfIntegralElements⟩
  rcases subsingleton_or_nontrivial E with he|he
  · exact isPerfectoidTateRing_of_subsingleton p E
  have : CharP E p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp0
  exact IsPerfectoidTateRing.of_perfectRing

variable [IsUniform B]

theorem problem34_finite_completed_reduced (hu : u.toRingHom.Finite)
    (h : ReducedCompletedFibres u) : IsPerfectoidTateRing p B := by
  let _ := u.toRingHom.toAlgebra
  have : Module.Finite A B := hu
  have := IsAdicHom.of_isTateRing u.continuous_toRingHom
  apply problem34_finite_reduced p P.plus P.isRingOfIntegralElements
  intro v hv hm
  let x : spa P.plus := ⟨v,hv⟩
  let _ := (isAnalyticPoint_of_isTateRing x.val).isTateRing_residueFieldCompletion
    ((mem_spa_iff _ _).mp x.property).1
  obtain ⟨E,_,_,_,_,W,a,j,hpush,hr⟩ := h x hm
  let _ := (residueFieldCompletionMap x.val).toAlgebra
  have := IsAdicHom.of_isTateRing (continuous_residueFieldCompletionMap
    ((mem_spa_iff _ _).mp x.property).1)
  exact reduced_finite_quotient_of_pushout (RingHom.algebraMap_toAlgebra _).symm
    (residueFieldCompletionHom_toRingHom P x) hpush v.supp (ker_residueFieldCompletionMap v)

/-- For finite maps of complete uniform Tate pairs in characteristic p over
a perfectoid base, the perfectoid completed fibre test is an equivalence. -/
theorem problem34_finite (hu : u.toRingHom.Finite) :
    IsPerfectoidTateRing p B ↔ PerfectFibres p u :=
  ⟨fun _ => perfect_fibres_of_perfectoid p u, fun h =>
    problem34_finite_completed_reduced p u hu (reduced_completed_of_perfect_fibres p u h)⟩


/-- For a sheafy finite target the same test detects a perfectoid atlas. -/
theorem problem34_finite_space (hu : u.toRingHom.Finite)
    (hQ : IsSheafyForEveryPresentation Q.plus) :
    PerfectoidAtlas (TauCeti.AdicSpace.ofPair Q hQ).obj ↔ PerfectFibres p u := by
  rw [← problem34_finite p u hu]
  exact ⟨fun h => isPerfectoidTateRing_iff_perfectRing.mpr (perfect_of_atlas p Q hQ h),
    atlas_of_perfectoid Q hQ⟩

end Result

open TauCeti.AdicSpace

/-- The complete counterexample with the additional assertion that its
structure map is not module finite. -/
def NonfiniteFibreCounterexample (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (R : Type) (_ : NormedCommRing R) (_ : IsDomain R) (_ : CharP R p)
    (_ : IsUltrametricDist R) (_ : CompleteSpace R) (_ : IsTateRing R)
    (S : Type) (_ : NormedCommRing S) (_ : IsDomain S) (_ : CharP S p)
    (_ : IsUltrametricDist S) (_ : CompleteSpace S) (_ : IsTateRing S)
    (hR : IsSheafyForEveryPresentation (Pair.powerBounded R).plus)
    (hS : IsSheafyForEveryPresentation (Pair.powerBounded S).plus)
    (u : Pair.Hom (Pair.powerBounded R) (Pair.powerBounded S)),
    (¬ u.toRingHom.Finite) ∧ IsPerfectoidTateRing p R ∧ IsStablyUniform S ∧ IsUniform S ∧ Isometry u.toRingHom ∧
    UniformSections (ofPair (Pair.powerBounded S) hS).obj ∧
    PerfectoidAtlas (ofPair (Pair.powerBounded R) hR).obj ∧
    PerfectFibres p u ∧ AdicPerfectFibres p hR hS u ∧
    (∀ (v : Spv S) (hv : v.IsContinuous),
      letI := (isAnalyticPoint_of_isTateRing v).isTateRing_residueFieldCompletion hv
      IsPerfectoidTateRing p (residueFieldValuation v).Completion) ∧
    ¬ PerfectoidAtlas (ofPair (Pair.powerBounded S) hS).obj


theorem problem34_nonfinite (p : ℕ) (h : p.Prime) (hne : p ≠ 2) :
    letI : Fact p.Prime := ⟨h⟩
    NonfiniteFibreCounterexample p := by
  have : Fact p.Prime := ⟨h⟩
  obtain ⟨R,_,_,_,_,_,_,S,_,_,_,_,_,_,hR,hS,u,hr,hs,hu,hi,hsec,hat,hfib,hadic,hres,hno⟩ :=
    problem34 p h hne
  exact ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    S,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    hR,hS,u,fun hf => hno ((problem34_finite_space p u hf hS).mpr hfib),
    hr,hs,hu,hi,hsec,hat,hfib,hadic,hres,hno⟩

theorem problem34_nonfinite_three : NonfiniteFibreCounterexample 3 :=
  problem34_nonfinite 3 Nat.prime_three (by decide)

end
end LocalPerfectoid.ScottishBook
