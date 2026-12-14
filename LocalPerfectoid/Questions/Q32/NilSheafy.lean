module
public import LocalPerfectoid.Questions.Q32.NilSheafyCoordinates
public import LocalPerfectoid.Questions.Q32.NilLocalization

/-!
# Split nilpotent extensions of stably uniform Tate rings are sheafy

We require continuous linear coordinates expressing the extension as
a summand of a finite free module over the split quotient. No uniformity
of the extension is required.
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook.SplitNil
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum LocalPerfectoid.Sparse

universe u v

/-- Tate rings with a finite splitting over a stably uniform Tate ring. -/
def OverStable (ι : Type u) [Fintype ι] (S : Type v) [CommRing S] [UniformSpace S]
    [IsTopologicalRing S] [IsTateRing S] : Prop :=
  ∃ (R : Type v) (_ : CommRing R) (_ : UniformSpace R) (_ : IsUniformAddGroup R)
    (_ : IsTopologicalRing R) (_ : IsTateRing R) (_ : CompleteSpace R) (_ : T2Space R)
    (_ : IsStablyUniform R), Nonempty (SplitNil R S ι)

variable {ι : Type u} [Fintype ι]

variable {S : Type v} [CommRing S] [UniformSpace S]
  [IsTopologicalRing S] [IsTateRing S]

theorem overStable_chart (h : OverStable ι S)
    (Q : PairOfDefinition S) (c : RationalChart S) : OverStable ι (c.model Q) := by
  obtain ⟨R,_,_,_,_,_,_,_,_,⟨d⟩⟩ := h
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := R)
  obtain ⟨e,_⟩ := d.localize c P Q
  let b := c.push d.proj
  have hu : IsStablyUniform (b.model P) :=
    P.isStablyUniform_completion_locTopology b.nums b.den (Localization.Away b.den) (b.hden P)
      (by rw [b.span];exact isOpen_univ)
  exact ⟨b.model P,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,hu,⟨e⟩⟩

theorem overStable_closed [IsUniformAddGroup S] [CompleteSpace S] [T2Space S]
    (h : OverStable ι S) : AllLaurentClosed S := by
  obtain ⟨R,_,_,_,_,_,_,_,_,⟨d⟩⟩ := h
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := R)
  have := IsStablyUniform.isUniform (A := R)
  apply d.all_closed P
  intro Q c i
  obtain ⟨e,he,_⟩ := d.localize c P Q
  exact ⟨e.l i,e.cl i,he i⟩

theorem sheafy [IsUniformAddGroup S] [CompleteSpace S] [T2Space S]
    {R : Type v} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R] [IsStablyUniform R]
    (d : SplitNil R S ι) : IsSheafyRing S := by
  apply sheafy_of_closed (C := OverStable ι) overStable_chart overStable_closed
  exact ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,⟨d⟩⟩

end LocalPerfectoid.ScottishBook.SplitNil
