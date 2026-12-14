module

public import LocalPerfectoid.Shared.Cover
public import LocalPerfectoid.Shared.Outer
public import LocalPerfectoid.Shared.SparseInner
public import LocalPerfectoid.Shared.ExtendedPerfect

/-!
# Perfectoidness of the four inner charts

On each inner chart the canonical homomorphism kills the positive-degree
terms. It therefore factors on finite sums through the contractive
degree-zero projection. The comparison ring is perfect by extraction of
roots term by term.
-/

public section
namespace LocalPerfectoid.Sparse.Coords.Model

open TauCeti.Huber

variable {p : ℕ} [Fact p.Prime] {F : Type*} [NontriviallyNormedField F]
    {A : Coords F p} (M : A.Model) [CharP F p] [CompleteSpace F]
    [IsUltrametricDist F] [IsTateRing A.ring]

omit [CharP F p] [CompleteSpace F] [IsUltrametricDist F] [IsTateRing A.ring] in
private theorem images_of_projects {E : Type*} [CommRing E] (φ : A.ring →+* E)
    (hz : ∀ (t : Term F), A.allowed t → 0 < t.d →
      ∀ x : A.ring, (x : F) = A.value t → φ x = 0)
    {x y : F} (h : A.Projects x y) :
    ∀ a b : A.ring, (a : F) = x → (b : F) = y → φ b = φ a := by
  induction h with
  | zero =>
    intro a b ha hb
    exact congrArg φ (Subtype.ext (hb.trans ha.symm))
  | term t ht =>
    intro a b ha hb
    by_cases hd : t.d = 0
    · rw [ite_eq_left hd] at hb
      exact congrArg φ (Subtype.ext (hb.trans ha.symm))
    · rw [ite_eq_right hd] at hb
      have hp := (A.allowed_grid (Fact.out : p.Prime).two_le ht).2.2.2.2.2.nonnegative
      rw [hz t ht (lt_of_le_of_ne hp (Ne.symm hd)) a ha, show b = 0 from Subtype.ext hb, map_zero]
  | @add x y u v h₁ h₂ ih₁ ih₂ =>
    intro a b ha hb
    let x' : A.ring := ⟨x, A.polynomials.le_topologicalClosure h₁.finite⟩
    let y' : A.ring := ⟨y, A.polynomials.le_topologicalClosure h₂.finite⟩
    let u' : A.ring := ⟨u, A.polynomials.le_topologicalClosure (A.zero_le h₁.target)⟩
    let v' : A.ring := ⟨v, A.polynomials.le_topologicalClosure (A.zero_le h₂.target)⟩
    rw [show a = x' + y' from Subtype.ext ha, show b = u' + v' from Subtype.ext hb,
      map_add, map_add, ih₁ x' u' rfl rfl, ih₂ y' v' rfl rfl]

include M in
private theorem perfectoid_of_retractZero (P : PairOfDefinition A.ring)
    (c : RationalChart A.ring)
    (hz : ∀ (t : Term F), A.allowed t → 0 < t.d →
      ∀ x : A.ring, (x : F) = A.value t → c.ι P x = 0) : c.Perfectoid P p := by
  have := perfect_extended M false
  have : IsTateRing A.polynomials.topologicalClosure := inferInstanceAs (IsTateRing A.ring)
  let g := (c.ι P).comp ((closureInclusion A.polynomials).comp (Subring.inclusion A.zero_le))
  have hg : Continuous g := (c.continuous_ι P).comp
    ((isometry_closureInclusion A.polynomials).continuous.comp
      (show Continuous (Subring.inclusion A.zero_le) from continuous_inclusion A.zero_le))
  exact RationalChart.perfectoid_of_finite_factor A.polynomials (A.extended false)
    c P p (A.retractZero M) (A.continuous_retractZero M) g hg
    (fun x => images_of_projects (c.ι P) hz (A.retractZero_spec M x)
      (closureInclusion A.polynomials x)
      (closureInclusion A.polynomials (Subring.inclusion A.zero_le (A.retractZero M x))) rfl rfl)

/-- Both signs of the inner P chart have perfectoid completed localisations. -/
theorem perfectoid_innerP (P : PairOfDefinition A.ring) (s : Bool) :
    (M.data.innerP s).Perfectoid P p := by
  let c := M.data.innerP s
  have hu := c.isUnit_ι P
  obtain ⟨hb, hx⟩ := M.data.innerP_bounds s (c.ι P) hu (c.isPowerBounded_fraction P)
  have hn := M.data.nil_of_bound (c.ι P) (c.continuous_ι P) M.nil_unitW hb
  exact M.perfectoid_of_retractZero P c
    (fun _ ht hd => A.vanish_P M s (c.ι P) (c.continuous_ι P) hu hn hx ht hd)

/-- Both signs of the inner Q chart have perfectoid completed localisations. -/
theorem perfectoid_innerQ (P : PairOfDefinition A.ring) (s : Bool) :
    (M.data.innerQ s).Perfectoid P p := by
  let c := M.data.innerQ s
  have hu := c.isUnit_ι P
  obtain ⟨hb, hy⟩ := M.data.innerQ_bounds s (c.ι P) hu (c.isPowerBounded_fraction P)
  have hn := M.data.nil_of_bound (c.ι P) (c.continuous_ι P) M.nil_unitW hb
  exact M.perfectoid_of_retractZero P c
    (fun _ ht hd => A.vanish_Q M s (c.ι P) (c.continuous_ι P) hu hn hy ht hd)

end LocalPerfectoid.Sparse.Coords.Model
