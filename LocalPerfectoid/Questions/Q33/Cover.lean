module
public import LocalPerfectoid.Questions.Q33.Cut

/-! # A single family of cutoff exponents over a rational cover

Start with a rational cover on the base. For each fixed cutoff on the open
being covered, a sufficiently large common exponent on the members of the
cover works upstairs. The exponents can then be enlarged independently.
-/

@[expose] public section
namespace ScottishThirtyThree

open TopologicalSpace TauCeti TauCeti.Huber TauCeti.ValuationSpectrum

variable {A C : Type*} [CommRing A] [TopologicalSpace A]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  {Ap : Subring A} {Cp : Subring C} {φ : A →+* C}
  (hc : Continuous φ) (hp : ∀ a ∈ Ap, φ a ∈ Cp) {t : C} (ht : IsPseudoUniformizer t)

include hc hp ht

/-- The cutoff chart over the covered open is quasi-compact. The lifted pieces with a
common cutoff form an increasing family of open unions covering this chart, so a single
exponent works. No finiteness or nonemptiness of the indexing type is required. -/
theorem cut_cover (T₀ : Finset A) (s₀ : A) (N₀ : ℕ) {ι : Type*}
    (T : ι → Finset A) (s : ι → A)
    (h : spaBasicOpen Ap T₀ s₀ ≤ ⨆ i, spaBasicOpen Ap (T i) (s i)) :
    ∃ N : ℕ, ∀ n ≥ N, spaBasicOpen Cp (cutNum φ t N₀ T₀) (φ s₀) ≤
      ⨆ i, spaBasicOpen Cp (cutNum φ t n (T i)) (φ (s i)) := by
  let V := spaBasicOpen Cp (cutNum φ t N₀ T₀) (φ s₀)
  let U (n : ℕ) := ⨆ i, spaBasicOpen Cp (cutNum φ t n (T i)) (φ (s i))
  have hm : Monotone U := fun _ _ hmn ↦
    iSup_mono fun i ↦ cut_mono ht Cp φ (T i) (s i) hmn
  have hcov : (V : Set (spa Cp)) ⊆ ⋃ n, (U n : Set (spa Cp)) := by
    intro y hy
    have hy₀ := ((mem_cut hc hp T₀ s₀ t N₀ y).mp hy).1
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (h hy₀)
    obtain ⟨n, hn⟩ := (exists_mem_cut hc hp ht (T i) (s i) y).mpr hi
    exact Set.mem_iUnion.mpr ⟨n, Opens.mem_iSup.mpr ⟨i, hn⟩⟩
  have hk : IsCompact (V : Set (spa Cp)) := isCompact_of_mem_spaRationalFamily
    (mem_spaRationalOpens.mp (spaBasicOpen_mem_spaRationalOpens (cut_open φ ht N₀ T₀)))
  obtain ⟨N, hN⟩ := hk.elim_directed_cover (fun n ↦ (U n : Set (spa Cp)))
    (fun n ↦ (U n).isOpen) hcov
    (fun m n ↦ ⟨max m n, hm (le_max_left _ _), hm (le_max_right _ _)⟩)
  exact ⟨N, fun _ hn ↦ le_trans (show V ≤ U N from hN) (hm hn)⟩

/-- Impose an independently prescribed lower bound on each exponent. Intersecting each
piece with the initial chart makes this an exact cover, as required in the Čech diagram. -/
theorem cut_cover_inter (T₀ : Finset A) (s₀ : A) (N₀ : ℕ) {ι : Type*}
    (T : ι → Finset A) (s : ι → A)
    (h : spaBasicOpen Ap T₀ s₀ ≤ ⨆ i, spaBasicOpen Ap (T i) (s i)) (r : ι → ℕ) :
    ∃ n : ι → ℕ, (∀ i, r i ≤ n i) ∧
      spaBasicOpen Cp (cutNum φ t N₀ T₀) (φ s₀) =
        ⨆ i, spaBasicOpen Cp (cutNum φ t N₀ T₀) (φ s₀) ⊓
          spaBasicOpen Cp (cutNum φ t (n i) (T i)) (φ (s i)) := by
  obtain ⟨N, hN⟩ := cut_cover hc hp ht T₀ s₀ N₀ T s h
  refine ⟨fun i ↦ max N (r i), fun i ↦ le_max_right _ _, le_antisymm ?_
    (iSup_le fun i ↦ inf_le_left)⟩
  intro y hy
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hN N le_rfl hy)
  exact Opens.mem_iSup.mpr ⟨i, hy, cut_mono ht Cp φ (T i) (s i) (le_max_left N (r i)) hi⟩

end ScottishThirtyThree
