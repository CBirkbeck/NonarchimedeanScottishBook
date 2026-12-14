module

public import LocalPerfectoid.Questions.Q11.ElevenAdmissibility
public import TauCeti.RingTheory.Affinoid.Subdomain.Preimage

@[expose] public section

/-!
# Problem 11. Open immersions on affinoid test objects

A family of Laurent charts in a polydisc presents a separated space by gluing
along their full intersections. We describe the resulting inclusion by its
functor of points on strict affinoids. A test morphism lifts if its restriction
to every member of some finite affinoid subdomain cover factors through one of
the charts. These local lifts are unique and agree on overlaps by the universal
property of the intersection. The functor is a subfunctor of the polydisc.

We compare this subfunctor with the subfunctor represented by an admissible open.
The definition of admissibility uses arbitrary affinoid subdomains and all
affinoid algebra maps, as in Conrad, *Several approaches to non-archimedean
geometry*, Definition 2.2.6. The comparison characterises open immersion for
these presentations.
-/

open TauCeti

namespace ScottishEleven

universe u

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A B D : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing D] [Algebra K D] {d : ℕ}

/-- The classical definition on an affinoid. A witnessing family may have any
cardinality, and its members may be arbitrary affinoid subdomains. -/
def AdmissibleOpen (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {A : Type u} [CommRing A] [Algebra K A]
    (U : Set (MaximalSpectrum A)) : Prop :=
  ∃ P : Set (Set (MaximalSpectrum A)), ⋃₀ P = U ∧
    (∀ V ∈ P, ∃ (B : Type u) (_ : CommRing B) (_ : Algebra K B) (φ : A →ₐ[K] B),
      IsAffinoidSubdomainMap φ V) ∧
    ∀ (B : Type u) [CommRing B] [Algebra K B] (hB : IsAffinoidAlgebra K B)
      (φ : A →ₐ[K] B), Set.range (hB.maximalSpectrumComap φ) ⊆ U →
      ∃ F ⊆ P, F.Finite ∧ Set.range (hB.maximalSpectrumComap φ) ⊆ ⋃₀ F

/-- Existence of local analytic lifts on a finite affinoid cover, using actual
homomorphisms into the coordinate rings of the pieces of the test space. -/
def Lifts (C : ℕ → Chart K d) (φ : Disc K d →ₐ[K] B) : Prop :=
  ∃ F : Set (Set (MaximalSpectrum B)), F.Finite ∧ ⋃₀ F = Set.univ ∧
    ∀ V ∈ F, ∃ (D : Type u) (_ : CommRing D) (_ : Algebra K D)
      (ψ : B →ₐ[K] D) (n : ℕ),
      IsAffinoidSubdomainMap ψ V ∧
      ∃! χ : (C n).Ring →ₐ[K] D, χ.comp (C n).inclusion = ψ.comp φ

/-- Two different local lifts on the same piece come from a unique lift to
the overlap, with its prescribed maps to each chart. -/
theorem overlap (C E : Chart K d) (hD : IsAffinoidAlgebra K D)
    (α : C.Ring →ₐ[K] D) (β : E.Ring →ₐ[K] D)
    (h : α.comp C.inclusion = β.comp E.inclusion) :
    ∃! γ : (C.inter E).Ring →ₐ[K] D, γ.comp (C.inter E).inclusion = α.comp C.inclusion := by
  apply (C.subdomain_inter E).existsUnique_algHom hD
  exact Set.subset_inter (C.subdomain.range_maximalSpectrumComap_comp_subset hD α)
    (h.symm ▸ E.subdomain.range_maximalSpectrumComap_comp_subset hD β)

/-- Inside the polydisc, the inclusion presented by the glued charts identifies
its functor of points with that of an admissible open. -/
def IsOpenImmersion (C : ℕ → Chart K d) : Prop :=
  ∃ U : Set (MaximalSpectrum (Disc K d)), AdmissibleOpen K U ∧
    ∀ (B : Type u) [CommRing B] [Algebra K B] (hB : IsAffinoidAlgebra K B)
      (φ : Disc K d →ₐ[K] B),
      Lifts C φ ↔ Set.range (hB.maximalSpectrumComap φ) ⊆ U

variable {C : ℕ → Chart K d} {φ : Disc K d →ₐ[K] B}

/-- An affinoid morphism lifts exactly when its image is covered by finitely
many of the chart images. -/
theorem lifts_iff (hB : IsAffinoidAlgebra K B) :
    Lifts C φ ↔ ∃ N, ∀ x, ∃ n ≤ N, hB.maximalSpectrumComap φ x ∈ (C n).points := by
  classical
  constructor
  · rintro ⟨F,hF,hcov,h⟩
    have hsub (V : Set (MaximalSpectrum B)) (hV : V ∈ F) :
        ∃ n, ∀ x ∈ V, hB.maximalSpectrumComap φ x ∈ (C n).points := by
      obtain ⟨D,_,_,ψ,n,hψ,χ,hχ,-⟩ := h _ hV
      have hr := (C n).subdomain.range_maximalSpectrumComap_comp_subset hψ.isAffinoidAlgebra χ
      rw [hχ,hB.maximalSpectrumComap_comp hψ.isAffinoidAlgebra] at hr
      refine ⟨n,fun x hx ↦ ?_⟩
      rw [← hψ.range_maximalSpectrumComap hB] at hx
      obtain ⟨y,rfl⟩ := hx
      exact hr ⟨y,rfl⟩
    choose! n hn using hsub
    obtain ⟨N,hN⟩ := (hF.image n).bddAbove
    refine ⟨N,fun x ↦ ?_⟩
    obtain ⟨V,hV,hx⟩ := Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ x : x ∈ ⋃₀ F)
    exact ⟨n V,hN ⟨V,hV,rfl⟩,hn V hV x hx⟩
  · rintro ⟨N,hN⟩
    let pre (n) := hB.maximalSpectrumComap φ ⁻¹' (C n).points
    refine ⟨pre '' Set.Iic N,(Set.finite_Iic N).image pre,Set.eq_univ_of_forall ?_,?_⟩
    · intro x
      obtain ⟨n,hn,hx⟩ := hN x
      exact Set.mem_sUnion.mpr ⟨pre n,⟨n,hn,rfl⟩,hx⟩
    · rintro _ ⟨n,_,rfl⟩
      obtain ⟨D,_,_,ψ,hψ⟩ := (C n).subdomain.exists_preimage isAffinoidAlgebra_tate hB φ
      refine ⟨D,inferInstance,inferInstance,ψ,n,hψ,
        (C n).subdomain.existsUnique_algHom hψ.isAffinoidAlgebra _ ?_⟩
      rw [hB.maximalSpectrumComap_comp hψ.isAffinoidAlgebra, Set.range_comp,
        hψ.range_maximalSpectrumComap hB]
      exact Set.image_preimage_subset _ _

/-- Naturality of the subfunctor on affinoid test objects. -/
theorem Lifts.comp (h : Lifts C φ) (hB : IsAffinoidAlgebra K B)
    (hD : IsAffinoidAlgebra K D) (ψ : B →ₐ[K] D) : Lifts C (ψ.comp φ) := by
  obtain ⟨N,hN⟩ := (lifts_iff hB).mp h
  apply (lifts_iff hD).mpr
  rw [hB.maximalSpectrumComap_comp hD]
  exact ⟨N,fun x ↦ hN _⟩

/-- Membership in the subfunctor descends along every finite affinoid subdomain
cover of a test object. -/
theorem lifts_local (hB : IsAffinoidAlgebra K B)
    (F : Set (Set (MaximalSpectrum B))) (hF : F.Finite) (hcov : ⋃₀ F = Set.univ)
    (h : ∀ V ∈ F, ∃ (D : Type u) (_ : CommRing D) (_ : Algebra K D)
      (ψ : B →ₐ[K] D), IsAffinoidSubdomainMap ψ V ∧ Lifts C (ψ.comp φ)) :
    Lifts C φ := by
  classical
  have hsub (V : Set (MaximalSpectrum B)) (hV : V ∈ F) :
      ∃ M, ∀ x ∈ V, ∃ n ≤ M, hB.maximalSpectrumComap φ x ∈ (C n).points := by
    obtain ⟨D,_,_,ψ,hψ,h'⟩ := h _ hV
    obtain ⟨M,hM⟩ := (lifts_iff hψ.isAffinoidAlgebra).mp h'
    rw [hB.maximalSpectrumComap_comp hψ.isAffinoidAlgebra] at hM
    refine ⟨M,fun x hx ↦ ?_⟩
    rw [← hψ.range_maximalSpectrumComap hB] at hx
    obtain ⟨y,rfl⟩ := hx
    exact hM y
  choose! m hm using hsub
  obtain ⟨N,hN⟩ := (hF.image m).bddAbove
  refine (lifts_iff hB).mpr ⟨N,fun x ↦ ?_⟩
  obtain ⟨V,hV,hx⟩ := Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ x : x ∈ ⋃₀ F)
  obtain ⟨n,hn,h'⟩ := hm V hV x hx
  exact ⟨n,hn.trans (hN ⟨V,hV,rfl⟩),h'⟩

/-- All charts map to the source and every arrow to the source locally factors
through them by definition of Lifts. -/
theorem lifts_chart (C : ℕ → Chart K d) (n : ℕ) : Lifts C (C n).inclusion := by
  refine (lifts_iff (C n).subdomain.isAffinoidAlgebra).mpr ⟨n,fun x ↦ ⟨n,le_rfl,?_⟩⟩
  exact (C n).subdomain.range_maximalSpectrumComap_subset ⟨x,rfl⟩

theorem AffinoidTest.admissible (h : AffinoidTest C) :
    AdmissibleOpen K (⋃ n, (C n).points) := by
  let P := fun n ↦ (C n).points
  refine ⟨Set.range P,Set.sUnion_range P,?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨(C n).Ring,inferInstance,inferInstance,(C n).inclusion,(C n).subdomain⟩
  · intro B _ _ hB φ hφ
    obtain ⟨N,hN⟩ := h B hB φ (fun x ↦ Set.mem_iUnion.mp (hφ ⟨x,rfl⟩))
    refine ⟨P '' Set.Iic N,Set.image_subset_range _ _,(Set.finite_Iic N).image P,?_⟩
    rintro _ ⟨x,rfl⟩
    obtain ⟨n,hn,hx⟩ := hN x
    exact Set.mem_sUnion.mpr ⟨P n,⟨n,hn,rfl⟩,hx⟩

/-- The classical test exactly characterises open immersion for this atlas. -/
theorem isOpenImmersion_iff : IsOpenImmersion C ↔ AffinoidTest C := by
  constructor
  · rintro ⟨U,_,hU⟩ B _ _ hB φ hφ
    have hC (n : ℕ) : (C n).points ⊆ U := by
      have h := (hU _ (C n).subdomain.isAffinoidAlgebra _).mp (lifts_chart C n)
      rwa [(C n).subdomain.range_maximalSpectrumComap isAffinoidAlgebra_tate] at h
    apply (lifts_iff hB).mp
    apply (hU B hB φ).mpr
    rintro _ ⟨x,rfl⟩
    obtain ⟨n,hx⟩ := hφ x
    exact hC n hx
  · intro h
    refine ⟨_,h.admissible,?_⟩
    intro B _ _ hB φ
    rw [lifts_iff hB,Set.range_subset_iff]
    simp only [Set.mem_iUnion]
    refine ⟨?_,h B hB φ⟩
    rintro ⟨N,hN⟩ x
    obtain ⟨n,_,hn⟩ := hN x
    exact ⟨n,hn⟩

end ScottishEleven
