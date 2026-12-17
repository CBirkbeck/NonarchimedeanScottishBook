module

public import LocalPerfectoid.Questions.Q11.RigidGluing

/-! # Laurent atlases as rigid spaces on the large site -/

@[expose] public section
noncomputable section
namespace ScottishEleven.Rigid

open TauCeti AffinoidSubdomain CategoryTheory Aff

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {d : ℕ} (C : ℕ → Chart K d)

abbrev disc (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (d : ℕ) : Aff K := of (A := Disc K d) isAffinoidAlgebra_tate

abbrev coord (D : Chart K d) : Aff K := of D.subdomain.isAffinoidAlgebra

def family : Aff K ⥤ Type where
  obj B := { φ : Disc K d →ₐ[K] B // Lifts C φ }
  map {A B} f := TypeCat.ofHom fun φ ↦ ⟨AlgHom.comp f φ.val, φ.property.comp A.aff B.aff f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def incl : family C ⟶ points (disc K d) where
  app _ := TypeCat.ofHom Subtype.val
  naturality _ _ _ := rfl

theorem incl_inj (B : Aff K) : Function.Injective ((incl C).app B) := Subtype.val_injective

theorem incl_range (B : Aff K) (φ : Disc K d →ₐ[K] B) :
    φ ∈ Set.range ((incl C).app B) ↔ Lifts C φ :=
  ⟨by rintro ⟨x, rfl⟩; exact x.property, fun h ↦ ⟨⟨φ, h⟩, rfl⟩⟩

theorem family_isSheaf : AffinoidSheaf (family C) := by
  intro B I hI W hc s hs
  obtain ⟨φ, hφ, hu⟩ := hom_glue (A := disc K d) W hc (fun i ↦ (s i).val)
    (fun i j Z hi hj ↦ congrArg ((incl C).app _) (hs i j Z hi hj))
  have hφ' : Lifts C φ := by
    apply lifts_local B.aff (Set.range fun i ↦ (W i : Set (MaximalSpectrum B))) (Set.finite_range _)
    · rw [Set.sUnion_range]
      exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr (hc x)
    · rintro _ ⟨i, rfl⟩
      refine ⟨(W i).sections, inferInstance, inferInstance, (W i).toSections,
        (W i).isAffinoidSubdomainMap, ?_⟩
      erw [hφ]
      exact (s i).property
  exact ⟨⟨φ, hφ'⟩, fun i ↦ Subtype.ext (hφ i), fun b hb ↦
    Subtype.ext (hu b.val (fun i ↦ congrArg ((incl C).app _) (hb i)))⟩

def localChart (i : ℕ) : (family C).obj (coord (C i)) := ⟨_, lifts_chart C i⟩

theorem chart_range (i : ℕ) (B : Aff K) (x : (family C).obj B) :
    x ∈ Set.range ((yon (localChart C i)).app B) ↔
      Set.range (B.aff.maximalSpectrumComap x.val) ⊆ (C i).points := by
  constructor
  · rintro ⟨χ, rfl⟩
    exact (C i).subdomain.range_maximalSpectrumComap_comp_subset B.aff χ
  · intro h
    obtain ⟨χ, hχ, _⟩ := (C i).subdomain.existsUnique_algHom B.aff x.val h
    exact ⟨χ, Subtype.ext hχ⟩

theorem open_chart (i : ℕ) : OpenImmersion (yon (localChart C i)) := by
  refine ⟨fun B f g h ↦ (C i).subdomain.algHom_ext B.aff
    (congrArg ((incl C).app B) h), ?_⟩
  intro A y
  let _ : Fact (IsAffinoidAlgebra K (Disc K d)) := ⟨isAffinoidAlgebra_tate⟩
  refine ⟨((C i).domain.comap y.val).toStrongAdmissibleOpen, fun B φ ↦ ?_⟩
  rw [chart_range]
  change Set.range (B.aff.maximalSpectrumComap (φ.comp y.val)) ⊆ _ ↔ _
  rw [A.aff.maximalSpectrumComap_comp B.aff, Set.range_comp, Set.image_subset_iff,
    coe_toStrongAdmissibleOpen, coe_comap, Chart.domain, coe_ofMap]

theorem family_cover : Covers (localChart C) := by
  intro B x
  obtain ⟨N, hN⟩ := (lifts_iff B.aff).mp x.property
  let _ : Fact (IsAffinoidAlgebra K (Disc K d)) := ⟨isAffinoidAlgebra_tate⟩
  let W (i : Fin (N + 1)) := (C i).domain.comap x.val
  refine ⟨_, inferInstance, W, ?_, fun i ↦ ?_⟩
  · intro b
    obtain ⟨i, hi, h⟩ := hN b
    exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, (mem_comap _ _ _).mpr ((mem_ofMap _ _).mpr h)⟩
  · have h : (family C).map (toPiece (W i)) x ∈
        Set.range ((yon (localChart C i)).app (piece (W i))) := by
      rw [chart_range]
      change Set.range ((W i).isAffinoidAlgebra.maximalSpectrumComap
        ((W i).toSections.comp x.val)) ⊆ _
      rw [B.aff.maximalSpectrumComap_comp (W i).isAffinoidAlgebra,
        Set.range_comp, Set.image_subset_iff]
      have hh := (W i).isAffinoidSubdomainMap.range_maximalSpectrumComap_subset
      exact fun _ hm ↦ (mem_ofMap (C i).subdomain _).mp ((mem_comap _ _ _).mp (hh hm))
    obtain ⟨f, hf⟩ := h
    exact ⟨i, f, hf⟩

def pasted : Space K :=
  ⟨family C, family_isSheaf C, ℕ, fun i ↦ coord (C i), localChart C, open_chart C, family_cover C⟩

def morphism : pasted C ⟶ Sp (disc K d) := incl C

end ScottishEleven.Rigid
end
