module
public import LocalPerfectoid.Questions.Q16.PerfPair
public import LocalPerfectoid.Questions.Q16.GroupCriteria

/-! # Diamond atlases on all perfectoid spaces -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Space
open CategoryTheory Site Opposite

variable {p : ℕ} [Fact p.Prime] {J : GrothendieckTopology (Aff p)}
    (Y : Sheaf (topology J) (Type 1))

/-- An atlas lifts every section locally, on every perfectoid space. -/
def Covers {ι : Type} (U : ι → Aff p) (v : ∀ i, Sections Y (U i)) : Prop :=
  ∀ (T : Space p) (z : Y.obj.obj (op T)), ∃ S : Sieve T, S ∈ topology J T ∧
    ∀ (Z : Space p) (k : Z ⟶ T), S k → ∃ i, ∃ a : Z ⟶ (affine p).obj (U i),
      Y.obj.map k.op z = Y.obj.map a.op (v i)

/-- The atlas definition with a disjoint family of affinoid charts.
The relation is given by a perfectoid space representing its functor
on all perfectoid tests, and both projections are pro-étale. -/
def Diamond : Prop :=
  ∃ (ι : Type) (U : ι → Aff p) (v : ∀ i, Sections Y (U i)),
    Covers Y U v ∧ ∀ i j, AtlasPair Y (v i) (v j)

variable {A B : Aff p} (x : Sections Y A) (y : Sections Y B)

/-- Restriction of a chart section to the affinoid site. -/
def arrow : represent J A ⟶ (basisEquiv J).inverse.obj Y := value.symm x

theorem value_arrow : value (arrow Y x) = x :=
  value.apply_symm_apply _

theorem value_pull {U : Aff p} (k : U ⟶ A) :
    value (sectionMap J k ≫ arrow Y x) = Y.obj.map ((affine p).map k).op x :=
  (value_comp k (arrow Y x)).trans
    (congrArg (((basisEquiv J).inverse.obj Y).obj.map k.op) (value_arrow Y x))

theorem affine_agree (U : Aff p) (s : U.space ⟶ A.space) (t : U.space ⟶ B.space) :
    Agree Y x y ((affine p).obj U) s t ↔
      sectionMap J (show U ⟶ A from s) ≫ arrow Y x =
        sectionMap J (show U ⟶ B from t) ≫ arrow Y y := by
  let u : U ⟶ A := s
  let v : U ⟶ B := t
  constructor
  · intro h
    exact value.injective ((value_pull Y x u).trans (h.trans (value_pull Y y v).symm))
  · intro h
    exact (value_pull Y x u).symm.trans ((congrArg value h).trans (value_pull Y y v))

theorem covers_iff {ι : Type} (U : ι → Aff p) (v : ∀ i, Sections Y (U i)) :
    Covers Y U v ↔ Orbit.Lifts U (fun i ↦ arrow Y (v i)) := by
  constructor
  · intro h T z
    obtain ⟨S, hS, H⟩ := h ((affine p).obj T) (value (J := J) z)
    refine ⟨_, hS T (𝟙 _), ?_⟩
    intro Z k hk
    obtain ⟨i, a, ha⟩ := H ((affine p).obj Z) ((affine p).map k ≫ 𝟙 _) hk
    refine ⟨i, a, value.injective ?_⟩
    rw [Category.comp_id] at ha
    exact (value_comp k z).trans (ha.trans (value_pull Y (v i) (show Z ⟶ U i from a)).symm)
  intro h T z
  let S : Sieve T := {
    arrows := fun Z k ↦ ∃ i, ∃ a : Z ⟶ (affine p).obj (U i), Y.obj.map k.op z = Y.obj.map a.op (v i)
    downward_closed := by
      rintro Z W k ⟨i, a, ha⟩ f
      exact ⟨i, f ≫ a, by rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp,
        ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ha]⟩ }
  refine ⟨S, ?_, fun _ _ h' ↦ h'⟩
  intro X b
  obtain ⟨R, hR, H⟩ := h X (arrow Y (A := X) (Y.obj.map b.op z))
  refine J.superset_covering ?_ hR
  intro Z k hk
  obtain ⟨i, a, ha⟩ := H Z k hk
  have e := congrArg value ha
  refine ⟨i, (affine p).map a, ?_⟩
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  exact (value_pull Y (Y.obj.map b.op z) k).symm.trans (e.trans (value_pull Y (v i) a))

end ScottishSixteen.Support.Perf.Space
end
