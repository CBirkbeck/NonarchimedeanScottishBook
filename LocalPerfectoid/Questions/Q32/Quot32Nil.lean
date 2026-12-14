module

public import LocalPerfectoid.Questions.Q32.Desc32Transfer
public import LocalPerfectoid.Questions.Q32.NilResults
public import TauCeti.RingTheory.Huber.TensorProduct.Quotient.Basic

/-!
# Split nilpotent extensions of analytic coefficient quotients

Rational localization preserves the continuous dual coordinate system of a
split nilpotent extension. This passes closed Laurent embeddings to the
extension even if the quotient is not known to be stably uniform.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.ScottishBook.Quot32
open TauCeti.Huber TauCeti.Huber.CompletedTensor LocalPerfectoid.Sparse
open Desc32 SplitNil

variable {T C : Type} [CommRing T] [CommRing C] [UniformSpace C]
    [IsTopologicalRing C] [IsTateRing C]

def Thick (ι : Type) [Fintype ι] (J : Ideal T) (t : T →+* C)
    (S : Type) [CommRing S] [UniformSpace S] [IsTopologicalRing S] [IsTateRing S] : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : UniformSpace R) (_ : IsUniformAddGroup R)
    (_ : IsTopologicalRing R) (_ : IsTateRing R) (_ : CompleteSpace R) (_ : T2Space R),
    Descended J t R ∧ Nonempty (SplitNil R S ι)

variable {ι : Type} [Fintype ι] {J : Ideal T} {t : T →+* C}
    {S : Type} [CommRing S] [UniformSpace S] [IsTopologicalRing S] [IsTateRing S]

theorem Thick.chart (h : Thick ι J t S) (Q : PairOfDefinition S) (c : RationalChart S) :
    Thick ι J t (c.model Q) := by
  obtain ⟨R,_,_,_,_,_,_,_,hR,⟨d⟩⟩ := h
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := R)
  obtain ⟨e,_⟩ := d.localize c P Q
  exact ⟨(c.push d.proj).model P,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,hR.chart P _,⟨e⟩⟩

variable [IsUniformAddGroup C] [CompleteSpace C] [T2Space C] [IsStablyUniform C]
    [IsUniformAddGroup S] [CompleteSpace S] [T2Space S]

theorem Thick.closed (hJ : IdealCondition J t) (h : Thick ι J t S) :
    AllLaurentClosed S := by
  obtain ⟨R,_,_,_,_,_,_,_,hR,⟨d⟩⟩ := h
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := R)
  intro Q f _
  have hc : d.Coordinates P Q := by
    intro c i
    obtain ⟨e,he,_⟩ := d.localize c P Q
    exact ⟨e.l i,e.cl i,he i⟩
  apply d.pair_closed P Q hc (pos f) (neg f)
  rw [pos_push,neg_push]
  exact (Descended.closed hJ hR P _ ((neg (d.proj f)).hden P)).isInducing

theorem Thick.sheafy (hJ : IdealCondition J t) (h : Thick ι J t S) : IsSheafyRing S :=
  sheafy_of_closed (C := Thick ι J t) Thick.chart (Thick.closed hJ) h

section Tensor
variable (K A : Type) [CommRing K] [CommRing A] [TopologicalSpace K] [TopologicalSpace A]
    [IsTopologicalRing K] [IsTopologicalRing A] [IsTateRing K] [IsTateRing A]
    [TopologicalSpace T] [IsTopologicalRing T] [Algebra K A] [Algebra K T]
    [IsAdicHom (algebraMap K A)] [IsAdicHom (algebraMap K T)]
    [IsStablyUniform (CompletedTensor K A T)]
    {B R : Type} [CommRing B] [CommRing R] [TopologicalSpace B] [TopologicalSpace R]
    [IsTopologicalRing B] [IsTopologicalRing R] [IsTateRing B]
    [Algebra K B] [Algebra K R] [IsAdicHom (algebraMap K B)] [IsAdicHom (algebraMap K R)]

/-- Descent for split nilpotent extensions of arbitrary open coefficient quotients. -/
theorem tensor_nil (q : T →+* R) (hq : IsOpenQuotientMap q)
    (he : q.comp (algebraMap K T) = algebraMap K R)
    (d : SplitNil R B ι) (hd : ∀ x, d.inc (algebraMap K R x) = algebraMap K B x)
    (h : IdealCondition (RingHom.ker q) (inr K A T)) :
    IsSheafyRing (CompletedTensor K A B) := by
  have h0 : IsOpenQuotientMap (RingHom.id A) := .id
  have hi : (RingHom.id A).comp (algebraMap K A) = algebraMap K A := rfl
  have hR : Descended (RingHom.ker q) (inr K A T) (CompletedTensor K A R) := by
    refine ⟨CompletedTensor K A T,inferInstance,inferInstance,inferInstance,inferInstance,_,
      _,.base,isOpenQuotientMap_map hi he h0 hq,?_⟩
    have hbot : RingHom.ker (RingHom.id A) = ⊥ :=
      Ideal.ext fun x => RingHom.mem_ker.trans Ideal.mem_bot.symm
    rw [ker_map hi he h0 hq,hbot,Ideal.map_bot,bot_sup_eq]
  apply Thick.sheafy (ι := ι) h
  exact ⟨CompletedTensor K A R,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,hR,⟨d.tensor K A hd⟩⟩

end Tensor
end LocalPerfectoid.ScottishBook.Quot32
