module

public import LocalPerfectoid.Questions.Q11.ElevenBaseChange

/-!
# Problem 11: explicit Laurent-atlas formulation

The target is the separated Laurent-atlas and affinoid-test formulation of the
classical rigid question. Its comparison with the usual glued rigid category
is explained in the proof note. All proposition predicates are defined here.
The standard affinoid algebras, Laurent fractions and affinoid-subdomain maps
are TauCeti notions.

There is one imported nominal data type. Its exact declaration is reproduced
here (inside namespace `ScottishEleven`) to expose its fields while preserving
its existing Lean identity:

```lean
structure Chart (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) where
  r : ℕ
  s : ℕ
  f : Fin r → Disc K d
  g : Fin s → Disc K d
```

Thus a chart consists precisely of two finite lists of Tate-algebra equations;
its polydisc, Laurent ring, intersection and scalar extension are expanded below.
The one project import provides this nominal type and the existence of the
coefficient-extension map selected by `chartExtend`. It does not import the
counterexample theorem, separatedness proof or open-immersion proof. Moving
that type here would create a cycle with the selected-map existence lemma.

## The problem as posed

Problem 11 of Kedlaya's *Nonarchimedean Scottish Book*, proposed by Brian
Conrad, 18 December 2015 (wording lightly edited):

Let `k'/k` be an extension of fields complete for nontrivial nonarchimedean
absolute values, and let `U → X` be an open immersion of separated rigid
analytic spaces over `k`. Is its base extension to `k'` also an open immersion?

## What was known before

Yes for quasicompact immersions and for Zariski-open ones. The analogue for
Berkovich or Huber spaces is immediate. In general the base extension is an
injective local isomorphism. Conrad
(<https://math.stanford.edu/~conrad/papers/irredpaper.pdf>) states that the
general case is unknown to him.

These are earlier results and comments, not claims of this file. Sources and
search limits are in `LocalPerfectoid/Questions/README.md`.
-/

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000
universe u

open TauCeti ScottishEleven

namespace ScottishBook.Question11

/-- The strict closed polydisc algebra, with unit radii. -/
abbrev Disc (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ) :=
  _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin d ↦ 1)

section Charts
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] {d : ℕ}

/-- The chart ring is the quotient
`Disc K d ⟨U₀,...,Uᵣ₋₁,V₀,...,Vₛ₋₁⟩ / (Uᵢ - fᵢ, gⱼ Vⱼ - 1)`.
Its classical points satisfy `|fᵢ| ≤ 1` and `1 ≤ |gⱼ|`. The quotient and
its topology are TauCeti's standard `LaurentFraction` construction. -/
abbrev chartRing (C : Chart K d) := LaurentFraction C.f C.g

def chartInclusion (C : Chart K d) : Disc K d →ₐ[K] chartRing C :=
  IsScalarTower.toAlgHom K _ _

def chartInter (C D : Chart K d) : Chart K d :=
  ⟨C.r + D.r, C.s + D.s, Fin.append C.f D.f, Fin.append C.g D.g⟩

/-- Apply the ground-field map coefficient by coefficient. -/
def coeffMap (L : Type u) [NontriviallyNormedField L] [IsUltrametricDist L]
    [NormedAlgebra K L] : Disc K d →+* Disc L d :=
  TauCeti.MvPowerSeries.restrictedMapOfContinuous (continuous_algebraMap K L)

def chartBaseChange (C : Chart K d) (L : Type u) [NontriviallyNormedField L]
    [IsUltrametricDist L] [NormedAlgebra K L] : Chart L d :=
  ⟨C.r, C.s, coeffMap L ∘ C.f, coeffMap L ∘ C.g⟩

/-- Choose the coefficient-extension map on the quotient Laurent algebras.
The imported existence lemma has the following exact statement (in namespace
`ScottishEleven.Chart`, with the field/algebra instances displayed above):

```lean
theorem baseChange_chart (C : Chart K d) :
    ∃ Φ : C.Ring →+* (C.baseChange L).Ring, IsBaseChange K L Φ ∧
      ∀ a, Φ (C.inclusion a) = (C.baseChange L).inclusion (coeffMap L a)
```

Here its `IsBaseChange` is the original proposition structure whose three
fields are explicitly expanded in `BaseChange` below. Its Ring, baseChange,
inclusion and coeffMap are the original versions of the operations expanded
above. This definition retains the imported witness choice; the challenge does
not claim to construct that map independently. `ScalarExtension` below states
all these mapping and compatibility properties for the chosen maps. -/
def chartExtend (C : Chart K d) (L : Type u) [NontriviallyNormedField L]
    [IsUltrametricDist L] [NormedAlgebra K L] :
    chartRing C →+* chartRing (chartBaseChange C L) :=
  (C.baseChange_chart L).choose
end Charts

/-- The full scalar-extension universal property, expanded from the three
fields of the original `ScottishEleven.IsBaseChange` proposition structure. -/
def BaseChange (K L : Type u) [NontriviallyNormedField K] [NontriviallyNormedField L]
    [NormedAlgebra K L] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra L B] [TopologicalSpace A] [TopologicalSpace B]
    (f : A →+* B) : Prop :=
  Continuous f ∧
    (∀ c : K, f (algebraMap K A c) = algebraMap L B (algebraMap K L c)) ∧
    ∀ (T : Type u) [NormedCommRing T] [NormedAlgebra L T] [IsUltrametricDist T]
      [CompleteSpace T] (g : A →+* T), Continuous g →
      (∀ c : K, g (algebraMap K A c) = algebraMap L T (algebraMap K L c)) →
      ∃! h : B →+* T, Continuous h ∧
        (∀ c : L, h (algebraMap L B c) = algebraMap L T c) ∧ h.comp f = g

section Geometry
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A B T : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing T] [Algebra K T] {d : ℕ}

/-- The affinoid product is expressed by its algebraic universal property. -/
def AffinoidProduct (i : A →ₐ[K] T) (j : B →ₐ[K] T) : Prop :=
  IsAffinoidAlgebra K T ∧ ∀ (E : Type u) [CommRing E] [Algebra K E], IsAffinoidAlgebra K E →
    ∀ (a : A →ₐ[K] E) (b : B →ₐ[K] E),
    ∃! δ : T →ₐ[K] E, δ.comp i = a ∧ δ.comp j = b

/-- On each product chart, the diagonal maps onto the full overlap ring. -/
def ClosedDiagonal (C E : Chart K d) : Prop :=
  ∃ (P : Type u) (_ : CommRing P) (_ : Algebra K P)
    (i : chartRing C →ₐ[K] P) (j : chartRing E →ₐ[K] P)
    (δ : P →ₐ[K] chartRing (chartInter C E)), AffinoidProduct i j ∧
    (δ.comp i).comp (chartInclusion C) = chartInclusion (chartInter C E) ∧
    (δ.comp j).comp (chartInclusion E) = chartInclusion (chartInter C E) ∧
    Function.Surjective δ

def Separated (C : ℕ → Chart K d) : Prop :=
  ∀ i j, ClosedDiagonal (C i) (C j)

/-- Closedness of the diagonal of the ambient polydisc. -/
def SeparatedDisc (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (d : ℕ) : Prop :=
  ∃ (P : Type u) (_ : CommRing P) (_ : Algebra K P) (i j : Disc K d →ₐ[K] P)
    (δ : P →ₐ[K] Disc K d), AffinoidProduct i j ∧
    δ.comp i = AlgHom.id K (Disc K d) ∧ δ.comp j = AlgHom.id K (Disc K d) ∧
    Function.Surjective δ

/-- An admissible open admits an affinoid-domain cover whose pullback to any
affinoid test space has a finite subcover. -/
def AdmissibleOpen (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {A : Type u} [CommRing A] [Algebra K A]
    (U : Set (MaximalSpectrum A)) : Prop :=
  ∃ P : Set (Set (MaximalSpectrum A)), ⋃₀ P = U ∧
    (∀ V ∈ P, ∃ (B : Type u) (_ : CommRing B) (_ : Algebra K B) (φ : A →ₐ[K] B),
      IsAffinoidSubdomainMap φ V) ∧
    ∀ (B : Type u) [CommRing B] [Algebra K B] (hB : IsAffinoidAlgebra K B)
      (φ : A →ₐ[K] B), Set.range (hB.maximalSpectrumComap φ) ⊆ U →
      ∃ F ⊆ P, F.Finite ∧ Set.range (hB.maximalSpectrumComap φ) ⊆ ⋃₀ F

/-- A test map lifts uniquely to chart rings on a finite affinoid cover. -/
def Lifts (C : ℕ → Chart K d) (φ : Disc K d →ₐ[K] B) : Prop :=
  ∃ F : Set (Set (MaximalSpectrum B)), F.Finite ∧ ⋃₀ F = Set.univ ∧
    ∀ V ∈ F, ∃ (D : Type u) (_ : CommRing D) (_ : Algebra K D)
      (ψ : B →ₐ[K] D) (n : ℕ),
      IsAffinoidSubdomainMap ψ V ∧
      ∃! χ : chartRing (C n) →ₐ[K] D,
        χ.comp (chartInclusion (C n)) = ψ.comp φ

/-- The atlas has the same functor of affinoid test points as an admissible open. -/
def IsOpenImmersion (C : ℕ → Chart K d) : Prop :=
  ∃ U : Set (MaximalSpectrum (Disc K d)), AdmissibleOpen K U ∧
    ∀ (B : Type u) [CommRing B] [Algebra K B] (hB : IsAffinoidAlgebra K B)
      (φ : Disc K d →ₐ[K] B),
      Lifts C φ ↔ Set.range (hB.maximalSpectrumComap φ) ⊆ U

/-- Both restriction maps to an overlap commute with coefficient extension. -/
def Compatible (C D : Chart K d) (L : Type u) [NontriviallyNormedField L]
    [IsUltrametricDist L] [NormedAlgebra K L] : Prop :=
  ∃ (φ : chartRing C →ₐ[K] chartRing D)
    (ψ : chartRing (chartBaseChange C L) →ₐ[L] chartRing (chartBaseChange D L)),
    φ.comp (chartInclusion C) = chartInclusion D ∧
    ψ.comp (chartInclusion (chartBaseChange C L)) = chartInclusion (chartBaseChange D L) ∧
    (chartExtend D L).comp φ.toRingHom = ψ.toRingHom.comp (chartExtend C L)

/-- Universal mapping properties on the ambient polydisc, every chart and
every overlap, together with all inclusion/restriction compatibility squares. -/
def ScalarExtension (C : ℕ → Chart K d) (L : Type u) [NontriviallyNormedField L]
    [IsUltrametricDist L] [NormedAlgebra K L] : Prop :=
  BaseChange K L (coeffMap (K := K) (d := d) L) ∧
    (∀ i, BaseChange K L (chartExtend (C i) L) ∧
      ∀ a, chartExtend (C i) L (chartInclusion (C i) a) =
        chartInclusion (chartBaseChange (C i) L) (coeffMap L a)) ∧
    ∀ i j, BaseChange K L (chartExtend (chartInter (C i) (C j)) L) ∧
      chartBaseChange (chartInter (C i) (C j)) L =
        chartInter (chartBaseChange (C i) L) (chartBaseChange (C j) L) ∧
      Compatible (C i) (chartInter (C i) (C j)) L ∧
      Compatible (C j) (chartInter (C i) (C j)) L
end Geometry

/-- An open immersion of separated Laurent atlases which fails to be an
open immersion after a complete nonarchimedean extension of the ground field. -/
def Statement : Prop :=
  ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K) (_ : CompleteSpace K)
      (L : Type) (_ : NontriviallyNormedField L) (_ : IsUltrametricDist L) (_ : CompleteSpace L)
      (_ : NormedAlgebra K L) (C : ℕ → Chart K 2),
      SeparatedDisc K 2 ∧ Separated C ∧ IsOpenImmersion C ∧ ScalarExtension C L ∧
      SeparatedDisc L 2 ∧ Separated (fun n ↦ chartBaseChange (C n) L) ∧
      ¬ IsOpenImmersion (fun n ↦ chartBaseChange (C n) L)

end ScottishBook.Question11
end
