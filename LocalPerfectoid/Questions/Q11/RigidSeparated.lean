module

public import LocalPerfectoid.Questions.Q11.RigidDiagram

/-! # Separated rigid spaces and the Laurent gluing diagram -/

@[expose] public section
noncomputable section
namespace ScottishEleven.Rigid

open TauCeti CategoryTheory Aff

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {d : ℕ} (C : ℕ → Chart K d)

def single (A : Aff K) : Atlas (Sp A) Unit where
  U _ := A
  x _ := 𝟙 A
  open_chart _ := open_id _
  cover := by
    intro B a
    refine ⟨Unit, inferInstance, fun _ ↦ ⊤, fun x ↦ ⟨(), ?_⟩, fun _ ↦ ⟨(), ?_, ?_⟩⟩
    · rw [← SetLike.mem_coe, AffinoidSubdomain.coe_top]
      exact Set.mem_univ _
    · exact (⊤ : AffinoidSubdomain K B).toSections.comp a
    · rfl
  O _ _ := A
  l _ _ := AlgHom.id K A
  r _ _ := AlgHom.id K A
  square _ _ := rfl
  pullback i j B f g := by
    change f = g ↔ ∃! b : A →ₐ[K] B, b = f ∧ b = g
    exact ⟨fun e ↦ ⟨f, ⟨rfl, e⟩, fun _ h ↦ h.1⟩, fun ⟨_, ⟨h, h'⟩, _⟩ ↦ h.symm.trans h'⟩

theorem separated_sp (A : Aff K) : Space.Separated (Sp A) := by
  refine ⟨Unit, single A, fun i j ↦ ?_⟩
  obtain ⟨P, _, _, a, b, δ, h, h₁, h₂, h₃⟩ := affinoid_separated A.aff
  exact ⟨of h.1, a, b, δ, h, h₁, h₂, h₃⟩

variable (D E : Chart K d)

def left : D.Ring →ₐ[K] (D.inter E).Ring :=
  D.subdomain.lift (D.subdomain_inter E).isAffinoidAlgebra (D.inter E).inclusion
    ((D.subdomain_inter E).range_maximalSpectrumComap_subset.trans Set.inter_subset_left)

def right : E.Ring →ₐ[K] (D.inter E).Ring :=
  E.subdomain.lift (D.subdomain_inter E).isAffinoidAlgebra (D.inter E).inclusion
    ((D.subdomain_inter E).range_maximalSpectrumComap_subset.trans Set.inter_subset_right)

theorem left_comp : (left D E).comp D.inclusion = (D.inter E).inclusion :=
  IsAffinoidSubdomainMap.lift_comp ..

theorem right_comp : (right D E).comp E.inclusion = (D.inter E).inclusion :=
  IsAffinoidSubdomainMap.lift_comp ..

/-- The affinoid given by the combined Laurent inequalities represents
the pullback on arbitrary rigid test objects by pointwise evaluation. -/
theorem intersect (B : Aff K) (f : D.Ring →ₐ[K] B) (g : E.Ring →ₐ[K] B) :
    f.comp D.inclusion = g.comp E.inclusion ↔
      ∃! b : (D.inter E).Ring →ₐ[K] B, b.comp (left D E) = f ∧ b.comp (right D E) = g := by
  constructor
  · intro h
    obtain ⟨b, hb, hu⟩ := overlap D E B.aff f g h
    refine ⟨b, ⟨D.subdomain.algHom_ext B.aff ?_, E.subdomain.algHom_ext B.aff ?_⟩,
      fun c hc ↦ hu c ?_⟩
    · rw [AlgHom.comp_assoc, left_comp, hb]
    · rw [AlgHom.comp_assoc, right_comp, hb, h]
    · rw [← hc.1, AlgHom.comp_assoc, left_comp]
  · rintro ⟨b, ⟨rfl, rfl⟩, _⟩
    rw [AlgHom.comp_assoc, AlgHom.comp_assoc, left_comp, right_comp]

def atlas : Atlas (pasted C) ℕ where
  U i := coord (C i)
  x := localChart C
  open_chart := open_chart C
  cover := family_cover C
  O i j := coord ((C i).inter (C j))
  l i j := left (C i) (C j)
  r i j := right (C i) (C j)
  square i j := Subtype.ext ((left_comp _ _).trans (right_comp _ _).symm)
  pullback i j B f g := by
    refine Iff.trans ?_ (intersect (C i) (C j) B f g)
    exact ⟨fun h ↦ congrArg ((incl C).app B) h, fun h ↦ Subtype.ext h⟩

theorem closed_diagonal : (atlas C).ClosedDiagonal := by
  intro i j
  obtain ⟨P, _, _, a, b, δ, h, h₁, h₂, h₃⟩ := (C i).closedDiagonal (C j)
  have hO := ((C i).inter (C j)).subdomain.isAffinoidAlgebra
  exact ⟨of h.1, a, b, δ, h, (C i).subdomain.algHom_ext hO (h₁.trans (left_comp _ _).symm),
    (C j).subdomain.algHom_ext hO (h₂.trans (right_comp _ _).symm), h₃⟩

theorem separated_pasted : Space.Separated (pasted C) := ⟨ℕ, atlas C, closed_diagonal C⟩

end ScottishEleven.Rigid
end
