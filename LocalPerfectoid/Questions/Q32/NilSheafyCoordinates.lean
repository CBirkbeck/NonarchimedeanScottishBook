module
public import LocalPerfectoid.Questions.Q32.NilSheafyTransfer
public import LocalPerfectoid.Questions.Q32.NilLocalizationBasic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.LaurentCover.Uniform
import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# Closed embeddings via finite continuous coordinates

A continuous summand of a finite free module carries the topology induced
by its coordinates. Localising the coordinates on both Laurent pieces
therefore detects the original topology whenever the base has Laurent
closed embeddings.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.SplitNil
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Huber.PairOfDefinition
open Topology LocalPerfectoid.Sparse
attribute [local instance] Classical.decEq

section
variable {A B : Type*} [CommRing A] [CommRing B]

def pos (f : A) : RationalChart A :=
  ⟨1,{f,1},(Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (by simp))⟩

def neg (f : A) : RationalChart A :=
  ⟨f,{1},(Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (by simp))⟩

theorem pos_push (f : A) (φ : A →+* B) : (pos f).push φ = pos (φ f) := by
  unfold pos RationalChart.push
  simp

theorem neg_push (f : A) (φ : A →+* B) : (neg f).push φ = neg (φ f) := by
  unfold neg RationalChart.push
  simp

end

variable {R S ι : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [Fintype ι]
    (d : SplitNil R S ι)

omit [IsUniformAddGroup R] [IsTopologicalRing R] [IsUniformAddGroup S] in
theorem coord_inducing : IsInducing (fun y i => d.l i y) := by
  let L := fun y i => d.l i y
  let V : (ι → R) → S := fun a => ∑ i, d.inc (a i) * d.v i
  have hV : Continuous V :=
    continuous_finsetSum _ fun i _ => (d.ci.comp (continuous_apply i)).mul continuous_const
  have hL : Continuous L := continuous_pi d.cl
  have hVL : Function.LeftInverse V L := d.expand
  exact (IsEmbedding.of_leftInverse hVL hV hL).isInducing

variable [IsTateRing R] [CompleteSpace R] [T2Space R] [IsUniform R]
    [CompleteSpace S] [T2Space S]

def Coordinates (P : PairOfDefinition R) (Q : PairOfDefinition S) : Prop :=
  ∀ (c : RationalChart S) (i : ι),
    ∃ e : c.model Q → (c.push d.proj).model P,
      Continuous e ∧ ∀ y, e (c.ι Q y) = (c.push d.proj).ι P (d.l i y)

omit [IsUniformAddGroup R] [IsTateRing R] [CompleteSpace R] [T2Space R] [IsUniform R] in
theorem pair_closed (P : PairOfDefinition R) (Q : PairOfDefinition S)
    (h : d.Coordinates P Q) (c e : RationalChart S)
    (hb : IsInducing ((c.push d.proj).ι P |>.prod ((e.push d.proj).ι P))) :
    IsClosedEmbedding ((c.ι Q).prod (e.ι Q)) := by
  let ρ := (c.ι Q).prod (e.ι Q)
  let τ := ((c.push d.proj).ι P).prod ((e.push d.proj).ι P)
  have hρ : Continuous ρ := (c.continuous_ι Q).prodMk (e.continuous_ι Q)
  choose a ha hca using h c
  choose b hb' hcb using h e
  let ψ := fun t : c.model Q × e.model Q => fun i => (a i t.1,b i t.2)
  have hψ : Continuous ψ := continuous_pi fun i =>
    ((ha i).comp continuous_fst).prodMk ((hb' i).comp continuous_snd)
  have he : ψ ∘ ρ = Pi.map (fun _ : ι => τ) ∘ (fun y i => d.l i y) := by
    funext y i
    exact Prod.ext (hca i y) (hcb i y)
  have hπι : IsInducing (Pi.map (fun _ : ι => τ)) := IsInducing.piMap fun _ => hb
  have hi : IsInducing ρ := IsInducing.of_comp hρ hψ (he.symm ▸ hπι.comp d.coord_inducing)
  exact (AddMonoidHom.isUniformEmbedding_of_isEmbedding hi.isEmbedding).isClosedEmbedding

omit [T2Space S] [CompleteSpace S] in
theorem closed_base (P : PairOfDefinition R) (f : R) :
    IsInducing (((pos f).ι P).prod ((neg f).ι P)) := by
  have hh : P.HasDenominatorPower ({1} : Finset R) f (Localization.Away f) := (neg f).hden P
  exact (isClosedEmbedding_laurentCover_of_isUniform P f (Localization.Away (1 : R))
    (Localization.Away f) hh).isInducing

theorem all_closed (P : PairOfDefinition R) (h : ∀ Q, d.Coordinates P Q) :
    AllLaurentClosed S := by
  intro Q f hden
  refine d.pair_closed P Q (h Q) (pos f) (neg f) ?_
  rw [pos_push, neg_push]
  exact closed_base P (d.proj f)

end LocalPerfectoid.ScottishBook.SplitNil
