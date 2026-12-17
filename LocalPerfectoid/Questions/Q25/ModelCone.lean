module
public import LocalPerfectoid.Questions.Q25.ModelLocal
public import LocalPerfectoid.Questions.Q25.DenseFractions

/-! # Uniqueness of a locally approximable affinoid model -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Model

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function

open Topology TopologicalSpace UniformSpace CategoryTheory Filter
open ScottishTwentyOne.Tilde ScottishTwentyFive.Eventual.Local

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [IsTateRing A]
variable {B C : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsTateRing B]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [CompleteSpace C] [T2Space C] [IsTateRing C]
    (R : Pair C) (S : Pair B)
    (hs : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
variable (P : ℕ → PairOfDefinition A) (v : ℕ → A →+* B) (hc : ∀ n, Continuous (v n))
    (hp : ∀ n a, a ∈ powerBoundedSubring A → v n a ∈ S.plus)

variable (f : A →+* A) (hv : ∀ n a, v (n + 1) (f a) = v n a)
    (e : spa S.plus ≃ₜ Isometric.compatible f)
    (he : ∀ y i, ((e y).val i).val = ValuationSpectrum.comap (v i) y.val)

variable [IsUniform B]

omit [CompleteSpace A] in
include hv he in
/-- The locally approximable cone is isomorphic as a Huber pair to any
globally dense stably uniform model. -/
theorem comparison [IsStablyUniform C] (hr : IsSheafyForEveryPresentation R.plus)
    (u : ℕ → A →+* C) (huc : ∀ n, Continuous (u n))
    (hup : ∀ n a, a ∈ powerBoundedSubring A → u n a ∈ R.plus)
    (hu : ∀ n a, u (n + 1) (f a) = u n a) (hd : Dense (⋃ i, Set.range (u i)))
    (E : spa R.plus ≃ₜ Isometric.compatible f)
    (hE : ∀ x i, ((E x).val i).val = ValuationSpectrum.comap (u i) x.val)
    (hl : LocallyApproximable S hs Q hQ P v hc hp) :
    ∃ θ : C ≃+* B, Continuous θ ∧ Continuous θ.symm ∧ (∀ c, θ c ∈ S.plus ↔ c ∈ R.plus) ∧
      ∀ i, θ.toRingHom.comp (u i) = v i := by
  have : IsUniform C := IsStablyUniform.isUniform
  have hi (i : ℕ) (a : A) (ha : u i a ∈ R.plus) : v i a ∈ S.plus := by
    apply S.isRingOfIntegralElements.mem_of_forall_vle_one
    intro y hy
    obtain ⟨x, hx⟩ := E.surjective (e ⟨y, hy⟩)
    have ht := hE x i
    rw [hx, he] at ht
    rw [← map_one (v i), ← comap_vle, ht, comap_vle, map_one]
    exact ((mem_spa_iff _ _).mp x.property).2 _ ha
  obtain ⟨θ, hθ, hθp, huv⟩ := extend R S f u v hu hv (huc 0) (hc 0) hi hd
  let g := spaComapTopHom θ hθ hθp
  have hg : (g : spa S.plus → spa R.plus) = e.trans E.symm := by
    funext y
    apply E.injective
    rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    apply Subtype.ext
    funext i
    apply Subtype.ext
    rw [hE, he, show (g y).val = ValuationSpectrum.comap θ y.val
      from spaComap_val θ hθ R.plus S.plus hθp y, ValuationSpectrum.comap_comap, huv]
  have hsur : Surjective g := hg ▸ (e.trans E.symm).surjective
  have hii : IsInducing g := hg ▸ (e.trans E.symm).isInducing
  obtain ⟨W, hW⟩ := exists_pairOfDefinition_ringOfDefinition_le R.isRingOfIntegralElements.isOpen
  have honto := surjective_of_local R S hs W hW Q hQ θ hθ hθp P v hc hp hr u huc hup
    huv hsur hii hl
  have hback (x : C) (hx : θ x ∈ S.plus) : x ∈ R.plus := by
    apply R.isRingOfIntegralElements.mem_of_forall_vle_one
    intro w hw
    obtain ⟨y, hy⟩ := hsur ⟨w, hw⟩
    have hy' : ValuationSpectrum.comap θ y.val = w :=
      (spaComap_val θ hθ R.plus S.plus hθp y).symm.trans (congrArg Subtype.val hy)
    rw [← hy', comap_vle, map_one]
    exact ((mem_spa_iff _ _).mp y.property).2 _ hx
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := C)
  have hj := closed_of_bounded θ hθ (RingHom.id C) IsInducing.id π hπ.isUnit
    hπ.isTopologicallyNilpotent (isUniform_iff.mp ‹IsUniform C›)
    (S.isRingOfIntegralElements.isOpen.mem_nhds (zero_mem _))
    (fun x hx ↦ R.isRingOfIntegralElements.isPowerBounded_of_mem (hback x hx))
  let j := RingEquiv.ofBijective θ ⟨hj.injective, honto⟩
  refine ⟨j, hθ, hj.isInducing.continuous_iff.mpr ?_, fun c ↦ ⟨hback c, hθp c⟩, huv⟩
  change Continuous (j ∘ j.symm)
  simp only [Function.comp_def, RingEquiv.apply_symm_apply]
  exact continuous_id

omit [CompleteSpace A] in
include hv he in
/-- Existence of a globally dense perfectoid model forces every locally
approximable complete uniform affinoid model to be perfectoid and
globally dense. -/
theorem of_affinoid (p : ℕ) [Fact p.Prime] (H : AffinoidLimit f p)
    (hl : LocallyApproximable S hs Q hQ P v hc hp) :
    IsPerfectoidTateRing p B ∧ Dense (⋃ i, Set.range (v i)) := by
  obtain ⟨D, _, _, _, _, _, _, _, T, u, hD, ht, huc, hup, hu, hd, E, hE⟩ := H
  have := LocalPerfectoid.ScottishBook.Step.stable p D
  obtain ⟨θ, hθ, -, -, huv⟩ := comparison T S hs Q hQ P v hc hp f hv e he ht u huc hup hu hd E hE hl
  constructor
  · apply dense_fractions p θ.toRingHom hθ
    apply dense_univ.mono
    intro b _
    exact ⟨θ.symm b, 1, by rw [map_one]; exact isUnit_one,
      by change b * θ 1 = θ (θ.symm b); rw [map_one, mul_one, θ.apply_symm_apply]⟩
  intro b
  obtain ⟨c, rfl⟩ := θ.surjective b
  apply closure_minimal _ (isClosed_closure.preimage hθ) (hd c)
  intro x hx
  obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.mp hx
  exact subset_closure (Set.mem_iUnion.mpr ⟨i, a, (RingHom.congr_fun (huv i) a).symm⟩)

end ScottishTwentyFive.Eventual.Model
end
