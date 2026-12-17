module

public import LocalPerfectoid.Questions.Q39.Stalk
public import LocalPerfectoid.Questions.Q39.Limit
public import Mathlib.Algebra.Category.Ring.FilteredColimits

/-! # Direct limit at a center modulo powers of the pseudouniformizer

The directed system uses all affine blowup charts through the point and
product refinements. The local rings are taken at the actual center primes.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Center

open TauCeti.Huber TauCeti.ValuationSpectrum

variable {B : Type*} [CommRing B] [TopologicalSpace B] {R : Subring B}
  {π : R} {x : spa R}

/-- A chart of an admissible blowup through the specified analytic point. -/
structure Stage (π : R) (x : spa R) where
  i : Index π
  mem : x ∈ i.U

namespace Stage

def one (π : R) (x : spa R) : Stage π x where
  i := ⟨⊤, Ideal.fg_top R, ⟨0, by simp⟩, 1, by simp⟩
  mem := ⟨by simp, fun a _ ↦ by
    simpa only [Subring.coe_one, map_one] using valuation_le_one_of_mem_spa x.property a.property⟩

instance : Nonempty (Stage π x) := ⟨one π x⟩

theorem prod_one (i : Index π) (x : spa R) : i.prod (one π x).i = i := by
  cases i
  simp [Index.prod, one]

omit [TopologicalSpace B] in
theorem prod_assoc (i j k : Index π) : (i.prod j).prod k = i.prod (j.prod k) := by
  simp [Index.prod, mul_assoc]

omit [TopologicalSpace B] in
theorem prod_comm (i j : Index π) : i.prod j = j.prod i := by
  simp [Index.prod, mul_comm]

instance : Preorder (Stage π x) where
  le a b := ∃ j : Index π, b.i = a.i.prod j
  le_refl a := ⟨(one π x).i, (prod_one a.i x).symm⟩
  le_trans a b c hab hbc := by
    obtain ⟨j, hj⟩ := hab
    obtain ⟨k, hk⟩ := hbc
    exact ⟨j.prod k, by rw [hk, hj, prod_assoc]⟩

instance : IsDirectedOrder (Stage π x) where
  directed a b := ⟨⟨a.i.prod b.i, by rw [Index.U_prod]; exact ⟨a.mem, b.mem⟩⟩,
    ⟨b.i, rfl⟩, ⟨a.i, prod_comm ..⟩⟩

variable {a b c : Stage π x}

def restriction (h : a ≤ b) : a.i.C →ₐ[R] b.i.C := by
  rw [h.choose_spec]
  exact left a.i.mem h.choose.mem

theorem unique (h : a ≤ b) (φ ψ : a.i.C →ₐ[R] b.i.C) : φ = ψ := by
  apply Ideal.affineBlowup_algHom_ext
  rw [h.choose_spec]
  exact regular_left _ _ _ _

abbrev L (a : Stage π x) := Local x a.i.mem a.mem

instance instCommRingL (a : Stage π x) : CommRing a.L :=
  OreLocalization.instCommRing (R := ↥a.i.C) (S := (point a.i.mem ⟨x, a.mem⟩).asIdeal.primeCompl)

def transition (h : a ≤ b) : a.L →+* b.L :=
  localMap x a.i.mem b.i.mem a.mem b.mem (restriction h)

theorem transition_chart (h : a ≤ b) (z : a.i.C) :
    transition h (algebraMap a.i.C a.L z) = algebraMap b.i.C b.L (restriction h z) :=
  localMap_chart _ _ _ _ _ _ _

theorem transition_self (a : Stage π x) : transition (le_refl a) = RingHom.id a.L := by
  apply IsLocalization.ringHom_ext (point a.i.mem ⟨x, a.mem⟩).asIdeal.primeCompl
  apply RingHom.ext
  intro z
  rw [RingHom.comp_apply, RingHom.comp_apply, transition_chart,
    unique le_rfl (restriction (le_refl a)) (AlgHom.id R a.i.C)]
  rfl

theorem transition_trans (h : a ≤ b) (g : b ≤ c) :
    (transition g).comp (transition h) = transition (h.trans g) := by
  apply IsLocalization.ringHom_ext (point a.i.mem ⟨x, a.mem⟩).asIdeal.primeCompl
  apply RingHom.ext
  intro z
  simp only [RingHom.comp_apply, transition_chart]
  rw [← AlgHom.comp_apply, unique (h.trans g) ((restriction g).comp (restriction h))
    (restriction (h.trans g))]

def scalar (a : Stage π x) : a.L := localBase x a.i.mem a.mem π

theorem transition_scalar (h : a ≤ b) : transition h a.scalar = b.scalar := by
  unfold scalar localBase
  rw [RingHom.comp_apply, RingHom.comp_apply, transition_chart, (restriction h).commutes]

abbrev Q (n : ℕ) (a : Stage π x) := a.L ⧸ Ideal.span {a.scalar ^ n}

def reduce (n : ℕ) (a b : Stage π x) (h : a ≤ b) : Q n a →+* Q n b :=
  Ideal.quotientMap _ (transition h) (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow, transition_scalar]
    exact Ideal.subset_span (Set.mem_singleton _))

theorem reduce_mk (n : ℕ) (h : a ≤ b) (z : a.L) :
    reduce n a b h (Ideal.Quotient.mk _ z) = Ideal.Quotient.mk _ (transition h z) := rfl

instance directed (n : ℕ) :
    DirectedSystem (Q (π := π) (x := x) n) (reduce n · · ·) where
  map_self := by
    intro a y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [reduce_mk, transition_self, RingHom.id_apply]
  map_map := by
    intro c b a h g y
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [reduce_mk, reduce_mk, reduce_mk, ← RingHom.comp_apply (transition g) (transition h),
      transition_trans]

variable [IsTopologicalRing B] {P : PairOfDefinition B}
  (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) (hP : P.ringOfDefinition ≤ R)
  (x : spa R) (hπ : IsPseudoUniformizer (π : B))

abbrev Target (n : ℕ) := PlusStalk hR hP x ⧸ Ideal.span {plusBase hR hP x hπ π ^ n}

def evaluate (n : ℕ) (a : Stage π x) : Q n a →+* Target hR hP x hπ n :=
  Ideal.quotientMap _ (localPlus hR hP x hπ a.i.mem a.mem) (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow, scalar, localPlus_base]
    exact Ideal.subset_span (Set.mem_singleton _))

theorem evaluate_mk (n : ℕ) (a : Stage π x) (z : a.L) :
    evaluate hR hP x hπ n a (Ideal.Quotient.mk _ z) =
      Ideal.Quotient.mk _ (localPlus hR hP x hπ a.i.mem a.mem z) := rfl

theorem evaluate_reduce (n : ℕ) (a b : Stage π x) (h : a ≤ b) (z : Q n a) :
    evaluate hR hP x hπ n b (reduce n a b h z) = evaluate hR hP x hπ n a z := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [reduce_mk, evaluate_mk, evaluate_mk, transition,
    ← RingHom.comp_apply (localPlus hR hP x hπ b.i.mem b.mem), localPlus_natural]

def triple (f : Fin 3 → R) (hf : Admissible f π) : Index π :=
  ⟨ideal f, Submodule.fg_span (Set.finite_range f), hf, f 0, Ideal.subset_span
  (Set.mem_range_self _)⟩

def residue (n : ℕ) (a : Stage π x) : a.L →+* Q n a := Ideal.Quotient.mk _

theorem compare_surjective (ho : IsOpen (R : Set B)) (n : ℕ) (u : Target hR hP x hπ n) :
    ∃ a : Stage π x, ∃ z, u = evaluate hR hP x hπ n a z := by
  obtain ⟨f, hf, hx, z, hz⟩ := local_mod_surjective hR hP x hπ ho n u
  let a : Stage π x := ⟨triple f hf, hx⟩
  exact ⟨a, residue x n a z, hz⟩

omit [IsTopologicalRing B] in
theorem reduce_zero (n : ℕ) (a b : Stage π x) (h : a ≤ b) (z : a.L)
    (φ : a.i.C →ₐ[R] b.i.C)
    (hφ : b.scalar ^ n ∣ localMap x a.i.mem b.i.mem a.mem b.mem φ z) :
    reduce n a b h (Ideal.Quotient.mk _ z) = 0 := by
  rw [reduce_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    transition, unique h (restriction h) φ]
  exact hφ

theorem compare_zero (n : ℕ) (a : Stage π x) (y : Q n a)
    (h : evaluate hR hP x hπ n a y = 0) :
    ∃ (b : Stage π x) (hab : a ≤ b), reduce n a b hab y = 0 := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [evaluate_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, local_dvd_iff] at h
  obtain ⟨f, hf, hy, hz⟩ := h
  let b : Stage π x := ⟨a.i.prod (triple f hf), hy⟩
  have hab : a ≤ b := ⟨triple f hf, rfl⟩
  exact ⟨b, hab, reduce_zero x n a b hab z (left a.i.mem (triple f hf).mem) hz⟩

open CategoryTheory CategoryTheory.Limits

section System

universe v
variable {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  (A : ι → Type v) [∀ i, CommRing (A i)]
  (t : ∀ (i j : ι), i ≤ j → A i →+* A j) [DirectedSystem A (t · · ·)]
  {T : Type v} [CommRing T] (e : ∀ i, A i →+* T)
  (he : ∀ i j h z, e j (t i j h z) = e i z)

def system : ι ⥤ CommRingCat where
  obj i := CommRingCat.of (A i)
  map h := CommRingCat.ofHom (t _ _ h.le)
  map_id i := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    exact DirectedSystem.map_self' t y
  map_comp f g := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    exact (DirectedSystem.map_map' t f.le g.le y).symm

def systemCocone : Cocone (system A t) where
  pt := CommRingCat.of T
  ι :=
    { app := fun i ↦ CommRingCat.ofHom (e i)
      naturality := by
        intro i j f
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro z
        exact he i j f.le z }

def systemColimit
    (hsurj : ∀ u : T, ∃ i z, u = e i z)
    (hker : ∀ i z, e i z = 0 → ∃ j h, t i j h z = 0) :
    IsColimit (systemCocone A t e he) := by
  refine isColimitOfReflects (forget CommRingCat) (Types.FilteredColimit.isColimitOf' _ _ ?_ ?_)
  · exact hsurj
  intro i y z hy
  change A i at y z
  change e i y = e i z at hy
  obtain ⟨j, h, hj⟩ := hker i (y - z) (by rw [map_sub, hy, sub_self])
  rw [map_sub, sub_eq_zero] at hj
  exact ⟨j, homOfLE h, hj⟩

end System

/-- The filtered system of local rings at centers, modulo πⁿ. -/
def diagram (π : R) (x : spa R) (n : ℕ) : Stage π x ⥤ CommRingCat := system (Q n) (reduce n)

def cocone (n : ℕ) : Cocone (diagram π x n) :=
  systemCocone (ι := Stage π x) (T := Target hR hP x hπ n) (Q n) (reduce n)
    (evaluate hR hP x hπ n) (evaluate_reduce hR hP x hπ n)

/-- The integral presheaf stalk modulo πⁿ is the filtered colimit of
the center local rings modulo πⁿ along product refinements. -/
def stalkIsColimit (ho : IsOpen (R : Set B)) (n : ℕ) : IsColimit (cocone hR hP x hπ n) :=
  systemColimit (ι := Stage π x) (T := Target hR hP x hπ n) (Q n) (reduce n)
    (evaluate hR hP x hπ n) (evaluate_reduce hR hP x hπ n)
    (compare_surjective hR hP x hπ ho n) (compare_zero hR hP x hπ n)

/-- Categorical comparison, with the actual quotient stalk as target. -/
def stalkIso (ho : IsOpen (R : Set B)) (n : ℕ) :
    colimit (diagram π x n) ≅ CommRingCat.of (Target hR hP x hπ n) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (stalkIsColimit hR hP x hπ ho n)

/-- The same filtered cocone realizes the colimit of abelian groups. -/
def stalkAddIsColimit (ho : IsOpen (R : Set B)) (n : ℕ) :
    IsColimit ((forget₂ RingCat AddCommGrpCat).mapCocone
      ((forget₂ CommRingCat RingCat).mapCocone (cocone hR hP x hπ n))) :=
  isColimitOfPreserves (forget₂ RingCat AddCommGrpCat)
    (isColimitOfPreserves (forget₂ CommRingCat RingCat) (stalkIsColimit hR hP x hπ ho n))

end Stage
end ScottishThirtyNine.Charts.Center
end
