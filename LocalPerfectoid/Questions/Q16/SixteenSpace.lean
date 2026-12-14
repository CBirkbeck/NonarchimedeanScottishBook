module
public import Mathlib.Topology.Compactification.OnePoint.Basic

@[expose] public section

open Set Topology OnePoint
namespace ScottishSixteen
universe u v
noncomputable section

abbrev P := OnePoint (ℕ × Bool)
abbrev A := OnePoint (ℕ × P)

local instance natLC : LocallyCompactSpace ℕ :=
  ⟨fun x _ h ↦ ⟨{x}, mem_nhds_discrete.mpr rfl, singleton_subset_iff.mpr
    (mem_nhds_discrete.mp h), isCompact_singleton⟩⟩

local instance compactP : T4Space P := ⟨⟩
local instance compactA : T4Space A := ⟨⟩

/-!
# The profinite spaces for Problem 16

P is a sequence of two-element sets converging to a single fixed point.
A is a sequence of copies of P converging to another point. Each is
realized as a one-point compactification with its genuine topology.
-/

theorem t2_P : T2Space P := inferInstance
theorem t2_A : T2Space A := inferInstance

private theorem separated_onePoint (X : Type) [TopologicalSpace X]
    (h : ∀ x : X, ∃ s : Set X, IsClopen s ∧ IsCompact s ∧ x ∈ s)
    [TotallySeparatedSpace X] : TotallySeparatedSpace (OnePoint X) := by
  have hh {x : X} {z : OnePoint X} (hne : (x : OnePoint X) ≠ z) :
      ∃ U : Set (OnePoint X), IsClopen U ∧ (x : OnePoint X) ∈ U ∧ z ∈ Uᶜ := by
    obtain ⟨s, hs, hc, hx⟩ := h x
    have hd : IsClopen (OnePoint.some '' s) :=
      ⟨OnePoint.isClosed_image_coe.mpr ⟨hs.isClosed,hc⟩, OnePoint.isOpen_image_coe.mpr hs.isOpen⟩
    induction z using OnePoint.rec with
    | infty => exact ⟨_, hd, mem_image_of_mem _ hx, OnePoint.infty_notMem_image_coe⟩
    | coe y =>
      obtain ⟨t, ht, hxt, hyt⟩ := totallySeparatedSpace_iff_exists_isClopen.mp
        (inferInstance : TotallySeparatedSpace X) (show x ≠ y from fun e ↦ hne (e ▸ rfl))
      refine ⟨OnePoint.some '' (s ∩ t), ⟨OnePoint.isClosed_image_coe.mpr
        ⟨(hs.inter ht).isClosed, hc.inter_right ht.isClosed⟩, OnePoint.isOpen_image_coe.mpr (hs.inter ht).isOpen⟩,
        mem_image_of_mem _ ⟨hx,hxt⟩, ?_⟩
      rintro ⟨z,hz,hzy⟩
      exact hyt ((OnePoint.coe_injective hzy) ▸ hz.2)
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro x y hxy
  induction x using OnePoint.rec with
  | coe x => exact hh hxy
  | infty =>
    obtain ⟨y,rfl⟩ := OnePoint.ne_infty_iff_exists.mp (Ne.symm hxy)
    obtain ⟨s,hs,hy,hx⟩ := hh (OnePoint.coe_ne_infty y)
    exact ⟨_,hs.compl,hx,fun h ↦ h hy⟩

theorem separated_P : TotallySeparatedSpace P :=
  separated_onePoint _ fun x ↦ ⟨{x},isClopen_discrete _,isCompact_singleton,rfl⟩

attribute [local instance] separated_P

theorem separated_A : TotallySeparatedSpace A :=
  separated_onePoint _ fun x ↦
    ⟨({x.1} : Set ℕ) ×ˢ (univ : Set P), (isClopen_discrete _).prod isClopen_univ,
      isCompact_singleton.prod isCompact_univ, rfl, trivial⟩

def flipP : P ≃ₜ P :=
  (Equiv.toHomeomorphOfDiscrete
    (Equiv.prodCongr (Equiv.refl ℕ) (⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool))).onePointCongr

def flip : A ≃ₜ A :=
  ((Homeomorph.refl ℕ).prodCongr flipP).onePointCongr

def row (n : ℕ) (p : P) : A := OnePoint.some (n,p)
def atom (n m : ℕ) (b : Bool) : A := row n (OnePoint.some (m,b))

theorem row_continuous (n : ℕ) : Continuous (row n) :=
  OnePoint.continuous_coe.comp (continuous_const.prodMk continuous_id)

@[simp] theorem flip_row (n : ℕ) (p : P) : flip (row n p) = row n (flipP p) := rfl
@[simp] theorem flipP_infty : flipP ∞ = ∞ := rfl

@[simp] theorem flip_atom (n m : ℕ) (b : Bool) :
    flip (atom n m b) = atom n m (!b) := rfl

@[simp] theorem flip_flip (x : A) : flip (flip x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x =>
    obtain ⟨n,p⟩ := x
    induction p using OnePoint.rec with
    | infty => rfl
    | coe y =>
      obtain ⟨m,b⟩ := y
      cases b <;> rfl

end
end ScottishSixteen
