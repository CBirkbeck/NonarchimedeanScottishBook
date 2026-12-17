module
public import LocalPerfectoid.Questions.Q20.LaurentSplit
import Mathlib.Tactic.Ring

/-! # Almost integral surjectivity on a Laurent overlap -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Laurent
open TauCeti.Huber.PairOfDefinition UniformSpace ScottishNine.Laurent
attribute [local instance] Classical.decEq
open TauCeti TauCeti.Huber TauCeti.Perfectoid LocalPerfectoid.ScottishBook.Step
open Polynomial Filter Topology
variable {A B C E : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsTateRing C]
    [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [IsTateRing E]
    {l : A →+* B} {r : A →+* C} {s : B →+* E} {t : C →+* E}
    (H : StrictCut l r s t) (u : A) (hl : IsPowerBounded (l u))
    (v : C) (hv : r u * v = 1) (hb : IsPowerBounded v)

omit [IsTopologicalRing A] [IsTateRing A] [IsTateRing E] hp [IsPerfectoidTateRing p A]
    [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
include H in
theorem image_closed : IsClosed (image s t : Set E) := by
  have he : (image s t : Set E) =
      delta s t '' ((powerBoundedSubring B : Set B) ×ˢ (powerBoundedSubring C : Set C)) := by
    ext z
    constructor
    · intro h
      obtain ⟨b, c, hb, hc, e⟩ := (image_mem s t).mp h
      exact ⟨(b, c), ⟨mem_powerBoundedSubring.mpr hb, mem_powerBoundedSubring.mpr hc⟩, e⟩
    · rintro ⟨⟨b, c⟩, ⟨hb, hc⟩, rfl⟩
      exact (image_mem s t).mpr ⟨b, c, mem_powerBoundedSubring.mp hb, mem_powerBoundedSubring.mp hc,
        rfl⟩
  have ho : IsOpen (image s t : Set E) := he ▸ H.open_diff _
    ((isOpen_powerBoundedSubring _).prod (isOpen_powerBoundedSubring _))
  exact (image s t).isClosed_of_isOpen ho

variable {S : Type} [CommRing S] [Algebra A S] [IsLocalization.Away (1 * u) S]
    (P : PairOfDefinition A) (hden : P.HasDenominatorPower ({u * u, u, 1} : Finset A) (1 * u) S)
    (f g : ℕ → powerBoundedSubring A)
    (hu : IsUnit (f 0 : A)) (he : u * (f 0 : A) = g 0)
    (hf : ∀ n, f (n + 1) ^ p = f n) (hg : ∀ n, g (n + 1) ^ p = g n)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A))
    (hd : (w ^ 2) ^ p ∣ (p : powerBoundedSubring A))
local notation "V" => ({u * u, u, 1} : Finset A)
include H hl hv hb hu he hf hg hw hd hden in
theorem lift :
    letI := P.locUniformSpace V (1 * u) S hden
    letI := P.isUniformAddGroup_locUniformSpace V (1 * u) S hden
    letI := P.isTopologicalRing_locUniformSpace V (1 * u) S hden
    ∀ (k : S →+* E), Continuous k → DenseRange k → (∀ a, k (algebraMap A S a) = s (l a)) →
      (∀ z, IsPowerBounded (k z) → IsPowerBounded z) →
      ∀ z : E, IsPowerBounded z → s (l (w : A)) ^ 3 * z ∈ image s t := by
  let _ := P.locUniformSpace V (1 * u) S hden
  have _ := P.isUniformAddGroup_locUniformSpace V (1 * u) S hden
  have _ := P.isTopologicalRing_locUniformSpace V (1 * u) S hden
  have _ := P.isHuberRing_locUniformSpace V (1 * u) S hden
  have hc : Continuous (algebraMap A S) := by
    have h := P.continuous_algebraMap_locTopology V (1 * u) S hden
    rw [← P.locUniformSpace_toTopologicalSpace V _ S hden] at h
    exact h
  have : IsTateRing S := IsTateRing.of_continuous hc
  intro k _ hk heq href z hz
  obtain ⟨x, hx, hx', hxu, hx0⟩ := family (S := S) u f g hu he hf hg
  let j := (algebraMap A S).comp (powerBoundedSubring A).subtype
  let D := polys j x
  let i := incl j x
  have ho := contains u P hden x hx' hx0
  have hi : IsLocalization.Away (g 0 : A) S :=
    IsLocalization.Away.of_associated (r := 1 * u) ⟨hu.unit, by rw [one_mul]; exact he⟩
  have hi' : IsPseudoUniformizer (i w : S) := hw.map hc
  have hi'' : ∀ a : D, (i w ^ 2) ^ p ∣ a ^ p → i w ∣ a :=
    lower f g hu hf hg x hx hx' hxu w hw hd
  have hclose : IsClosed {e : E | s (l (w : A)) ^ 3 * e ∈ image s t} :=
    (image_closed H).preimage (continuous_const.mul continuous_id)
  suffices hs : Set.range k ∩ (powerBoundedSubring E : Set E) ⊆
      {e : E | s (l (w : A)) ^ 3 * e ∈ image s t} by
    apply hclose.closure_subset_iff.mpr hs
    exact mem_closure_iff.mpr (fun U hU hzU ↦ by
      obtain ⟨y, h₁, h₂⟩ := hk.exists_mem_open (hU.inter (isOpen_powerBoundedSubring E))
        ⟨z, hzU, mem_powerBoundedSubring.mpr hz⟩
      exact ⟨k y, h₁, ⟨y, rfl⟩, h₂⟩)
  rintro _ ⟨⟨y, rfl⟩, hy⟩
  have hy' := bounded_loss D ho (i w) hi' hi'' y (href y (mem_powerBoundedSubring.mp hy))
  have hh := polynomial s t l r H.cl H.cr H.comm u hl v hv hb k heq f g hu he hf hg x hx hy'
  change k ((algebraMap A S (w : A)) ^ 3 * y) ∈ _ at hh
  rwa [map_mul, map_pow, heq] at hh

end ScottishTwenty.Laurent
end
