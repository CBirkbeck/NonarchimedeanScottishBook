module

public import LocalPerfectoid.Questions.Q16.FiniteSite
public import LocalPerfectoid.Questions.Q16.AdicQuotient

/-! # The ambient quotient relation on the affinoid perfectoid site

Tests are all affinoid perfectoid spaces in characteristic p with all
adic-space morphisms. The finite-cover calculation works for the v-site
and for any coarser topology on these tests.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti TauCeti.Huber TauCeti.AdicSpace TauCeti.Perfectoid CategoryTheory
open ScottishSixteen.ProfiniteChart

/-- Affinoid perfectoid test objects. We impose p = 0 also on the empty test. -/
structure Aff (p : ℕ) [Fact p.Prime] where
  R : Type
  [ring : CommRing R]
  [uniform : UniformSpace R]
  [add : IsUniformAddGroup R]
  [top : IsTopologicalRing R]
  [complete : CompleteSpace R]
  [t2 : T2Space R]
  [tate : IsTateRing R]
  [perf : IsPerfectoidTateRing p R]
  zero : (p : R) = 0
  integral : Pair R
  sheafy : IsSheafyForEveryPresentation integral.plus

variable (p : ℕ) [Fact p.Prime]

attribute [instance] Aff.ring Aff.uniform Aff.add Aff.top Aff.complete Aff.t2 Aff.tate Aff.perf

variable {p} in
abbrev Aff.space (X : Aff p) : AdicSpace.{0} := ofPair X.integral X.sheafy

instance : Category.{0} (Aff p) where
  Hom X Y := X.space ⟶ Y.space
  id X := 𝟙 X.space
  comp f g := f ≫ g
  id_comp f := Category.id_comp (show _ ⟶ _ from f)
  comp_id f := Category.comp_id (show _ ⟶ _ from f)
  assoc f g h := Category.assoc (show _ ⟶ _ from f) g h

def forget : Aff p ⥤ AdicSpace.{0} where
  obj X := X.space
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def underlying : Aff p ⥤ Type where
  obj X := X.space.obj
  map {X Y} f := TypeCat.ofHom (show X.space ⟶ Y.space from f).hom.base
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev vTopology := Site.topology (underlying p)

variable (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [CharP F p] [IsPerfectoidField p F]

def profinite (T : Type) [TopologicalSpace T] [CompactSpace T] : Aff p where
  R := C(T, F)
  perf := perfectoid F T p
  zero := by rw [← map_natCast (algebraMap F C(T, F)), CharP.cast_eq_zero F p, map_zero]
  integral := pair C(T, F)
  sheafy := ProfiniteChart.sheafy F p T

abbrev closed (S : Set ℕ) := profinite p F (piece S)

def inc (S : Set ℕ) : closed p F S ⟶ profinite p F K := probe F p S

theorem range_principal (S : Set ℕ) (n : ℕ) :
    points F p K (pt n) ∈ Set.range ((underlying p).map (inc p F S)) ↔ n ∈ S := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨t, rfl⟩ := (points F p (piece S)).surjective x
    exact pt_piece.mp (show pt n ∈ piece S from
      (points F p K).injective ((probe_points F p S t).symm.trans hx) ▸ t.property)
  · exact fun h ↦ ⟨_, probe_points F p S ⟨pt n, pt_piece.mpr h⟩⟩

variable {J : GrothendieckTopology (Aff p)} (hJ : J ≤ vTopology p)
    (I : Sys) (hI : SupportIdeal I)

abbrev c (S : Set ℕ) := Site.sectionMap J (inc p F S)

/-- The two sheets in actual sheaves of sets on the site. -/
def gluing : Sheets (c (J := J) p F) I :=
  Site.sheets J (inc p F) I
    (Site.closed_of_points (underlying p) (inc p F) J hJ I hI
      (fun n ↦ points F p K (pt n)) (range_principal p F))

/-- In the v-topology the two sheets agree on the closed probe indexed
by S precisely when S lies in the prescribed support ideal. -/
theorem v_kernel :
    let X := gluing p F (J := vTopology p) le_rfl I hI
    agreement (c (J := vTopology p) p F) X.left X.right = I :=
  (gluing p F (J := vTopology p) le_rfl I hI).kernel

end ScottishSixteen.Support.Perf
end
