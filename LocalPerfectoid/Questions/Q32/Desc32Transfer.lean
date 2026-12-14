module
public import LocalPerfectoid.Questions.Q32.Desc32Cover
public import LocalPerfectoid.Questions.Q32.Desc32Criterion
public import LocalPerfectoid.Questions.Q32.Quot32
import Mathlib.RingTheory.Ideal.Prod

/-!
# Quotient descent for completed rational charts

The Laurent cover of a quotient lifts to a Laurent cover upstairs.
The overlap is used only to test a closed condition. No comparison
of the two overlaps and no flatness of the quotient are required.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Desc32
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum LocalPerfectoid.Sparse
open Topology SplitNil

variable {T : Type} [CommRing T]

section Transfer
variable {U X Y W D E F : Type} [CommRing U] [CommRing X] [CommRing Y] [CommRing W]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
  [CommRing D] [CommRing E] [CommRing F]
  [UniformSpace D] [IsUniformAddGroup D] [CompleteSpace D]
  [IsTopologicalRing D] [IsTateRing D]
  [TopologicalSpace E] [TopologicalSpace F] [IsTopologicalRing E] [IsTopologicalRing F]
  [TopologicalSpace.IsCompletelyMetrizableSpace E] [TopologicalSpace.IsCompletelyMetrizableSpace F]

theorem transfer (t : T →+* U) (J : Ideal T)
    (l : U →+* X) (m : U →+* Y) (w : U →+* W)
    (u : X →+* W) (v : Y →+* W) (hu : u.comp l = w) (hv : v.comp m = w)
    (hc : Continuous (diff u v)) (hi : Function.Injective (l.prod m))
    (hex : Function.Exact (l.prod m) (diff u v)) (hg : Function.Surjective (diff u v))
    (q : U →+* D) (q₁ : X →+* E) (q₂ : Y →+* F)
    (hq : Function.Surjective q) (h₁ : IsOpenQuotientMap q₁) (h₂ : IsOpenQuotientMap q₂)
    (hk : RingHom.ker q = J.map t)
    (hk₁ : RingHom.ker q₁ = J.map (l.comp t)) (hk₂ : RingHom.ker q₂ = J.map (m.comp t))
    (a : D →+* E) (b : D →+* F) (ha : Continuous a) (hb : Continuous b)
    (ea : q₁.comp l = a.comp q) (eb : q₂.comp m = b.comp q)
    (hclosed : IsClosed (J.map (w.comp t) : Set W))
    (ht : letI := (w.comp t).toAlgebra; Function.Injective (J.subtype.rTensor W)) :
    IsClosedEmbedding (a.prod b) := by
  let _ := t.toAlgebra
  let _ := ((l.comp t).prod (m.comp t)).toAlgebra
  let _ := (w.comp t).toAlgebra
  let f : U →ₗ[T] X × Y := {
    toFun := l.prod m
    map_add' := map_add _
    map_smul' := by
      intro r x
      simp only [Algebra.smul_def,
        RingHom.algebraMap_toAlgebra, map_mul]
      rfl }
  let g : X × Y →ₗ[T] W := {
    toFun := diff u v
    map_add' := map_add _
    map_smul' := by
      intro r x
      rw [Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
        RingHom.algebraMap_toAlgebra]
      change u (l (t r) * x.1) - v (m (t r) * x.2) = w (t r) * (u x.1 - v x.2)
      rw [map_mul, map_mul, ← RingHom.comp_apply, hu, ← RingHom.comp_apply v, hv, mul_sub] }
  have hker : RingHom.ker (q₁.prodMap q₂) = J.map (algebraMap T (X × Y)) := by
    rw [RingHom.ker_prodMap, hk₁, hk₂, RingHom.algebraMap_toAlgebra, map_prod]
  have hh (x : U) : q₁.prodMap q₂ (f x) = a.prod b (q x) :=
    Prod.ext (RingHom.congr_fun ea x) (RingHom.congr_fun eb x)
  obtain ⟨hinj,he⟩ := descend J f g hi hex hg ht q (q₁.prodMap q₂) hq hk hker (a.prod b) hh
  apply closed_embedding _ (ha.prodMk hb) hinj
  have hop : IsOpenQuotientMap (q₁.prodMap q₂) := h₁.prodMap h₂
  apply hop.isQuotientMap.isCoinducing.isClosed_preimage.mp
  rw [he]
  exact hclosed.preimage hc

end Transfer

variable {C₀ D : Type}
    [CommRing C₀] [UniformSpace C₀] [IsTopologicalRing C₀] [IsTateRing C₀]
    [CommRing D] [UniformSpace D] [IsTopologicalRing D] [IsTateRing D]

/-- Quotients of members of the tower by the extended coefficient ideal. -/
def Descended (J : Ideal T) (t₀ : T →+* C₀) (S : Type)
    [CommRing S] [UniformSpace S] [IsTopologicalRing S] [IsTateRing S] : Prop :=
  ∃ (C : Type) (_ : CommRing C) (_ : UniformSpace C) (_ : IsTopologicalRing C)
    (_ : IsTateRing C) (t : T →+* C) (q : C →+* S),
      Tower t₀ t ∧ IsOpenQuotientMap q ∧ RingHom.ker q = (J.map t).closure

variable {J : Ideal T} {t₀ : T →+* C₀}

theorem Descended.chart (h : Descended J t₀ D) (Q : PairOfDefinition D) (d : RationalChart D) :
    Descended J t₀ (d.model Q) := by
  obtain ⟨C,_,_,_,_,t,q,ht,hq,hk⟩ := h
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := C)
  obtain ⟨c,r,hr,_,he⟩ := Quot32.chart_lift q hq t J hk P Q d
  exact ⟨c.model P,inferInstance,inferInstance,inferInstance,inferInstance,_,
    r,ht.chart P c,hr,he⟩

variable [IsUniformAddGroup C₀] [CompleteSpace C₀] [T2Space C₀] [IsStablyUniform C₀]
    [IsUniformAddGroup D] [CompleteSpace D] [T2Space D]

omit [T2Space D] in
set_option maxHeartbeats 800000 in
theorem Descended.closed (h : IdealCondition J t₀) (hD : Descended J t₀ D) :
    AllLaurentClosed D := by
  obtain ⟨C,_,_,_,_,t,q,ht,hq,hk⟩ := hD
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := C)
  have _ := ht.addGroup
  have _ := ht.hausdorff
  have _ := ht.complete
  have _ := ht.stable
  have _ := IsStablyUniform.isUniform (A := C)
  intro Q y hd
  obtain ⟨x,rfl⟩ := hq.surjective y
  have hpos := Quot32.chart_push q hq t J hk P Q (pos x)
  have hneg := Quot32.chart_push q hq t J hk P Q (neg x)
  rw [pos_push] at hpos
  rw [neg_push] at hneg
  obtain ⟨q₁,h₁,ha,hk₁⟩ := hpos
  obtain ⟨q₂,h₂,hb,hk₂⟩ := hneg
  rw [Ideal.closure_eq_of_isClosed _ (h ht).1] at hk
  rw [Ideal.closure_eq_of_isClosed _ (h (ht.chart P (pos x))).1] at hk₁
  rw [Ideal.closure_eq_of_isClosed _ (h (ht.chart P (neg x))).1] at hk₂
  obtain ⟨u,v,hu,hv,hc,he,hs⟩ := laurent P x
  have hi : Function.Injective (((pos x).ι P).prod ((neg x).ι P)) :=
    (closed_base P x).isEmbedding.injective
  have _ : (uniformity ((pos (q x)).model Q)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  have _ : (uniformity ((neg (q x)).model Q)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  obtain ⟨hw,htor⟩ := h (ht.chart P (overlap x))
  exact transfer t J _ _ _ u v hu hv hc hi he hs q q₁ q₂ hq.surjective h₁ h₂ hk hk₁ hk₂
    ((pos (q x)).ι Q) ((neg (q x)).ι Q)
    ((pos (q x)).continuous_ι Q) ((neg (q x)).continuous_ι Q) ha hb hw htor

/-- Sheafiness descends to coefficient quotients with closed extended ideals
and injective ideal inclusions after base change on all iterated charts. -/
theorem quotient_sheafy_of_ideal (q : C₀ →+* D) (hq : IsOpenQuotientMap q) (t₀ : T →+* C₀)
    (J : Ideal T) (hk : RingHom.ker q = (J.map t₀).closure) (h : IdealCondition J t₀) :
    IsSheafyRing D := by
  apply sheafy_of_closed (C := Descended J t₀) Descended.chart (Descended.closed h)
  exact ⟨C₀,inferInstance,inferInstance,inferInstance,inferInstance,t₀,q,.base,hq,hk⟩

theorem quotient_sheafy (q : C₀ →+* D) (hq : IsOpenQuotientMap q) (t₀ : T →+* C₀)
    (J : Ideal T) (hk : RingHom.ker q = (J.map t₀).closure) (h : Good J t₀) :
    IsSheafyRing D :=
  quotient_sheafy_of_ideal q hq t₀ J hk h.ideal

end LocalPerfectoid.ScottishBook.Desc32
