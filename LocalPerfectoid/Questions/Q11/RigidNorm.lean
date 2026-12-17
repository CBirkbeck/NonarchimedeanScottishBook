module

public import LocalPerfectoid.Questions.Q11.RigidAcross

/-! # Independence of affinoid presentation in the universal property -/

@[expose] public section
noncomputable section
namespace ScottishEleven.Rigid

open TauCeti CategoryTheory Aff

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    {B : Type} [NormedCommRing B] [NormedAlgebra L B] [IsUltrametricDist B] [CompleteSpace B]
    (hA : IsAffinoidAlgebra K A) (hB : IsAffinoidAlgebra L B)

theorem into_aff : Continuous (fun a : A ↦ (show of hA from a)) := by
  have := hA.isNoetherianRing
  exact (of hA).aff.continuous_algHom (B := A) (AlgHom.id K A)

theorem from_aff : Continuous (fun a : of hA ↦ (show A from a)) :=
  hA.continuous_algHom (B := of hA) (AlgHom.id K A)

/-- When a Banach model of an affinoid algebra is in use, the canonical
affinoid topology is the topology of this model. -/
def change {e : A →+* B} (h : IsBaseChange K L e) : Across (of hA) (of hB) :=
  ⟨e, (into_aff hB).comp (h.continuous.comp (from_aff hA)), h.commutes⟩

theorem represents_change {e : A →+* B} (h : IsBaseChange K L e) :
    (change hA hB h).Represents := by
  intro E φ
  obtain ⟨f, ⟨_, hf, he⟩, hu⟩ := h.universal E φ.hom (φ.cont.comp (into_aff hA)) φ.scalar
  let g : B →ₐ[L] E := { f with commutes' := hf }
  refine ⟨g, Across.ext fun x ↦ DFunLike.congr_fun he x, fun g' e' ↦ ?_⟩
  have h' := hu g'.toRingHom ⟨(Aff.continuous g').comp (into_aff hB),
    g'.commutes, congrArg Across.hom e'⟩
  exact AlgHom.ext fun x ↦ DFunLike.congr_fun h' x

theorem into_quot (I : Ideal A) :
    Continuous (fun a : A ⧸ I ↦ (show of (hA.quotient I) from a)) := by
  have := hA.isClosed_ideal I
  exact into_aff (hA.quotient I)

theorem from_quot (I : Ideal A) :
    Continuous (fun a : of (hA.quotient I) ↦ (show A ⧸ I from a)) := by
  have := hA.isClosed_ideal I
  exact from_aff (hA.quotient I)

def changeQuot {I : Ideal A} {J : Ideal B} {e : A ⧸ I →+* B ⧸ J} (h : IsBaseChange K L e) :
    Across (of (hA.quotient I)) (of (hB.quotient J)) :=
  ⟨e, (into_quot hB J).comp (h.continuous.comp (from_quot hA I)), h.commutes⟩

theorem represents_changeQuot {I : Ideal A} {J : Ideal B} {e : A ⧸ I →+* B ⧸ J}
    (h : IsBaseChange K L e) : (changeQuot hA hB h).Represents := by
  have := hA.isClosed_ideal I
  have := hB.isClosed_ideal J
  exact represents_change (hA.quotient I) (hB.quotient J) h

end ScottishEleven.Rigid
end
