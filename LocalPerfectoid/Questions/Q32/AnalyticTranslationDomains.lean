module

public import LocalPerfectoid.Questions.Q32.AnalyticTranslationMixed
public import TauCeti.RingTheory.Huber.LocalizationTopology.Restriction
public import TauCeti.RingTheory.Huber.AdicHom.Localization

/-!
# Problem 32 for rational subdomains

Use the universal property of the completed tensor product to lift
restriction on the second factor. The universal property of the pulled
back rational domain gives an inverse on the image.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook
open TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Huber.CompletedTensor
open TauCeti.Perfectoid UniformSpace

namespace Domains
variable {B C : Type} [CommRing B] [CommRing C] [TopologicalSpace B] [TopologicalSpace C]
    [IsTopologicalRing B] [IsTopologicalRing C]

/-- The universal property of a completed rational localization, with
target a complete Tate ring. -/
structure Localizes (T : Finset B) (s : B) (f : B →+* C) : Prop where
  cont : Continuous f
  unit : IsUnit (f s)
  bounded : ∀ t ∈ T, IsPowerBounded (f t * ↑unit.unit⁻¹)
  extendsUniquely : ∀ (D : Type) [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
      [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T2Space D] (g : B →+* D),
      Continuous g → ∀ u : IsUnit (g s), (∀ t ∈ T, IsPowerBounded (g t * ↑u.unit⁻¹)) →
      ∃! r : C →+* D, Continuous r ∧ r.comp f = g

theorem localizes_concrete (P : PairOfDefinition B) (T : Finset B) (s : B) (S : Type)
    [CommRing S] [Algebra B S] [IsLocalization.Away s S] (h : P.HasDenominatorPower T s S) :
    letI := P.locUniformSpace T s S h
    letI := P.isUniformAddGroup_locUniformSpace T s S h
    letI := P.isTopologicalRing_locUniformSpace T s S h
    Localizes T s (P.toCompletionLoc T s S h) := by
  let _ := P.locUniformSpace T s S h
  have _ := P.isUniformAddGroup_locUniformSpace T s S h
  have _ := P.isTopologicalRing_locUniformSpace T s S h
  have u := P.isUnit_toCompletionLoc_of_dvd T s S h (dvd_refl s)
  refine ⟨P.continuous_toCompletionLoc T s S h,u,?_,?_⟩
  · intro t ht
    exact P.isPowerBounded_toCompletionLoc_mul_unit_inv T s S h (mul_one s).symm u
      (by simpa using ht)
  · intro D _ _ _ _ _ _ _ g hg hu hp
    exact P.existsUnique_continuous_ringHom_completion_locTopology T s S h hg.continuousAt hu hp

variable {T : Finset B} {s : B} {f : B →+* C}
    {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T2Space D]

omit [IsTopologicalRing B] in
omit [IsUniformAddGroup D] [IsTateRing D] [CompleteSpace D] [T2Space D] in
theorem Localizes.composed_bounded [IsTateRing C] (h : Localizes T s f)
    (g : C →+* D) (hg : Continuous g) (t : B) (ht : t ∈ T) :
    IsPowerBounded (g (f t) * ↑(h.unit.map g).unit⁻¹) := by
  have e : g (↑h.unit.unit⁻¹) = ↑(h.unit.map g).unit⁻¹ := by
    apply (h.unit.map g).mul_left_cancel
    rw [← map_mul, h.unit.mul_val_inv, map_one, (h.unit.map g).mul_val_inv]
  rw [← e, ← map_mul]
  exact (h.bounded t ht).map_of_isTateRing hg.continuousAt

omit [IsTopologicalRing B] in
theorem Localizes.ext [IsTateRing C] (h : Localizes T s f)
    (g k : C →+* D) (hg : Continuous g) (hk : Continuous k)
    (e : g.comp f = k.comp f) : g = k :=
  (h.extendsUniquely D (g.comp f) (hg.comp h.cont) (h.unit.map g)
    (h.composed_bounded g hg)).unique ⟨hg,rfl⟩ ⟨hk,e.symm⟩


omit [IsTopologicalRing B] in
theorem Localizes.factor [IsTateRing C] (h : Localizes T s f)
    {X W : Type} [CommRing X] [CommRing W] [TopologicalSpace X] [TopologicalSpace W]
    (i : B →+* X) (M : Finset X) (hM : (M : Set X) = i '' (T : Set B))
    (u : X →+* W) (hu : Localizes M (i s) u)
    (g : X →+* D) (v : C →+* D)
    (hg : Continuous g) (hv : Continuous v) (he : g.comp i = v.comp f) :
    ∃! r : W →+* D, Continuous r ∧ r.comp u = g := by
  have hh : ∃ y : IsUnit (g.comp i s),
      ∀ t ∈ T, IsPowerBounded (g.comp i t * ↑y.unit⁻¹) := by
    rw [he]
    exact ⟨h.unit.map v, h.composed_bounded v hv⟩
  obtain ⟨y,hy⟩ := hh
  refine hu.extendsUniquely D g hg y ?_
  intro x hx
  obtain ⟨t,ht,rfl⟩ := (show x ∈ i '' (T : Set B) by rw [← hM]; exact hx)
  exact hy t ht

variable (K A : Type) [CommRing K] [CommRing A] [TopologicalSpace K] [TopologicalSpace A]
    [IsTopologicalRing K] [IsTopologicalRing A] [IsTateRing K]
    [Algebra K A] [Algebra K B] [Algebra K C] [IsAdicHom (algebraMap K A)]
    [IsAdicHom (algebraMap K B)] [IsAdicHom (algebraMap K C)]

theorem tensor_stable_of_pulled [IsTateRing C] [IsStablyUniform D]
    (h : Localizes T s f) (hf : f.comp (algebraMap K B) = algebraMap K C)
    (M : Finset (CompletedTensor K A B))
    (hM : (M : Set _) = inr K A B '' (T : Set B))
    (u : CompletedTensor K A B →+* D) (hu : Localizes M (inr K A B s) u) :
    IsStablyUniform (CompletedTensor K A C) := by
  let i := inr K A B
  let i' := inr K A C
  let a := inl K A B
  let a' := inl K A C
  have hui : Continuous (u.comp i) := hu.cont.comp (continuous_inr K A B)
  obtain ⟨l,⟨hl,hel⟩,_⟩ := h.extendsUniquely D (u.comp i) hui hu.unit (fun t ht =>
    hu.bounded (i t) (show i t ∈ (M : Set _) by rw [hM]; exact ⟨t,ht,rfl⟩))
  have he : (u.comp a).comp (algebraMap K A) = l.comp (algebraMap K C) := by
    rw [← hf, ← RingHom.comp_assoc, hel, RingHom.comp_assoc, RingHom.comp_assoc,
      show a.comp (algebraMap K A) = i.comp (algebraMap K B) from inl_comp_algebraMap K A B]
  have hua : Continuous (u.comp a) := hu.cont.comp (continuous_inl K A B)
  let e := CompletedTensor.lift (u.comp a) l he hua hl
  have ec : Continuous e := continuous_lift _ _ _ _ _
  have hg : a'.comp (algebraMap K A) = (i'.comp f).comp (algebraMap K B) := by
    rw [RingHom.comp_assoc, hf]
    exact inl_comp_algebraMap K A C
  let g := CompletedTensor.lift a' (i'.comp f) hg (continuous_inl K A C)
    ((continuous_inr K A C).comp h.cont)
  have gc : Continuous g := continuous_lift _ _ _ _ _
  have gi : g.comp i = i'.comp f := lift_comp_inr _ _ _ _ _
  obtain ⟨r,⟨hr,her⟩,_⟩ := h.factor i M hM u hu g i' gc (continuous_inr K A C) gi
  have er : r.comp e = RingHom.id _ := by
    apply CompletedTensor.hom_ext (hr.comp ec) continuous_id
    · have ea : e.comp a' = u.comp a := lift_comp_inl _ _ _ _ _
      rw [RingHom.comp_assoc, ea, ← RingHom.comp_assoc, her, RingHom.id_comp]
      exact lift_comp_inl _ _ _ _ _
    · have ei : e.comp i' = l := lift_comp_inr _ _ _ _ _
      rw [RingHom.comp_assoc, ei, RingHom.id_comp]
      apply h.ext _ _ (hr.comp hl) (continuous_inr K A C)
      rw [RingHom.comp_assoc, hel, ← RingHom.comp_assoc, her, gi]
  refine Summand.stablyUniform e r.toAddMonoidHom (map_one r) ?_ ec hr
  intro x y
  change r (e x * y) = x * r y
  rw [map_mul, ← RingHom.comp_apply, er, RingHom.id_apply]

theorem tensor_stable_of_localizes [IsTateRing B] [IsTateRing C]
    [IsStablyUniform (CompletedTensor K A B)] (h : Localizes T s f)
    (hf : f.comp (algebraMap K B) = algebraMap K C)
    (hT : IsOpen (Ideal.span (T : Set B) : Set B)) :
    IsStablyUniform (CompletedTensor K A C) := by
  classical
  let X := CompletedTensor K A B
  let j := inr K A B
  let M := T.image j
  have hM : (M : Set X) = j '' (T : Set B) := Finset.coe_image
  have ho : IsOpen (Ideal.span (M : Set X) : Set X) := by
    rw [hM, ← Ideal.map_span, IsTateRing.eq_top_of_isOpen hT, Ideal.map_top]
    exact isOpen_univ
  obtain ⟨Q⟩ := IsHuberRing.nonempty_pairOfDefinition (A := X)
  let Y := Localization.Away (j s)
  let d := Q.hasDenominatorPower_of_isOpen_span M (j s) Y ho
  let _ := Q.locUniformSpace M (j s) Y d
  have _ := Q.isUniformAddGroup_locUniformSpace M (j s) Y d
  have _ := Q.isTopologicalRing_locUniformSpace M (j s) Y d
  have _ := Q.isTateRing_completion_locTopology_of_isTateRing M (j s) Y d
  have _ := Q.isStablyUniform_completion_locTopology M (j s) Y d ho
  exact tensor_stable_of_pulled K A h hf M hM (Q.toCompletionLoc M (j s) Y d)
    (localizes_concrete Q M (j s) Y d)

theorem tensor_stable [IsTateRing B] (hs : IsStablyUniform (CompletedTensor K A B))
    (P : PairOfDefinition B) (T : Finset B) (s : B) (S : Type)
    [CommRing S] [Algebra B S] [IsLocalization.Away s S] (d : P.HasDenominatorPower T s S)
    (hT : IsOpen (Ideal.span (T : Set B) : Set B)) :
    letI := P.locUniformSpace T s S d
    letI := P.isUniformAddGroup_locUniformSpace T s S d
    letI := P.isTopologicalRing_locUniformSpace T s S d
    letI := ((P.toCompletionLoc T s S d).comp (algebraMap K B)).toAlgebra
    letI : IsAdicHom (algebraMap K (Completion S)) :=
      IsAdicHom.comp (P.isAdicHom_toCompletionLoc T s S d)
        (inferInstanceAs (IsAdicHom (algebraMap K B)))
    IsStablyUniform (CompletedTensor K A (Completion S)) ∧
      IsSheafyRing (CompletedTensor K A (Completion S)) := by
  let _ := P.locUniformSpace T s S d
  have _ := P.isUniformAddGroup_locUniformSpace T s S d
  have _ := P.isTopologicalRing_locUniformSpace T s S d
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T s S d
  let _ := ((P.toCompletionLoc T s S d).comp (algebraMap K B)).toAlgebra
  have _ : IsAdicHom (algebraMap K (Completion S)) :=
    IsAdicHom.comp (P.isAdicHom_toCompletionLoc T s S d)
      (inferInstanceAs (IsAdicHom (algebraMap K B)))
  have h := tensor_stable_of_localizes K A (localizes_concrete P T s S d) rfl hT
  exact ⟨h,isSheafyRing_of_isStablyUniform⟩

end Domains

local notation:max "Disc" σ:max A:max =>
  MvPowerSeries.IsRestricted.subring (R := A) (fun _ : σ => 1)

/-- For every rational subdomain B of a unit polydisc over K,
the completed tensor with A is stably uniform and sheafy, including
in mixed characteristic. -/
theorem problem32_rational (K A : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
    [IsTateRing A] [NormedAlgebra K A] (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    {n : ℕ} (P : PairOfDefinition (Disc (Fin n) K))
    (T : Finset (Disc (Fin n) K)) (s : Disc (Fin n) K)
    (hT : IsOpen (Ideal.span (T : Set (Disc (Fin n) K)) : Set (Disc (Fin n) K))) :
    letI := tensorDiscAdic K A
    letI := gaussDiscAdic K n
    let S := Localization.Away s
    let d := P.hasDenominatorPower_of_isOpen_span T s S hT
    letI := P.locUniformSpace T s S d
    letI := P.isUniformAddGroup_locUniformSpace T s S d
    letI := P.isTopologicalRing_locUniformSpace T s S d
    letI := ((P.toCompletionLoc T s S d).comp (algebraMap K _)).toAlgebra
    letI : IsAdicHom (algebraMap K (Completion S)) :=
      IsAdicHom.comp (P.isAdicHom_toCompletionLoc T s S d) (gaussDiscAdic K n)
    IsStablyUniform (CompletedTensor K A (Completion S)) ∧
      IsSheafyRing (CompletedTensor K A (Completion S)) := by
  let _ := tensorDiscAdic K A
  let _ := gaussDiscAdic K n
  exact Domains.tensor_stable K A (problem32_gauss_all (A := A) K p n).1
    P T s (Localization.Away s) (P.hasDenominatorPower_of_isOpen_span T s _ hT) hT

end LocalPerfectoid.ScottishBook
