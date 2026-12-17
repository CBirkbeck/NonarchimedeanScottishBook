module

public import LocalPerfectoid.Questions.Q39.Transition
public import LocalPerfectoid.Questions.Q39.ExactStages

/-! # A refinement test defined entirely on the ring side

The definition uses only ideals, affine chart rings, their prime spectra,
local rings, and cohomology of the sheaves of local fractions. The
preimage condition specifies the underlying map of spectral spaces on
a subbasis. The map on stalks is the reduction of an R-algebra map.
Neither the topology of the Tate ring nor a choice of valuations occurs
in this test.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Center.Fibre

open CategoryTheory TopologicalSpace Opposite TauCeti.Huber TauCeti.ValuationSpectrum
  Inverse

universe v
variable {B : Type v} [CommRing B] {R : Subring B} {π : R} {i j : Model π} (n : ℕ)

/-- Pullback along a product refinement, specified by its action on
principal opens and on germs. -/
def ProductMap (j : Model π) (f : TopCat.of (Fibre (i * j)) ⟶ TopCat.of (Fibre i))
    (a : additiveSheaf n i ⟶ (push f).obj (additiveSheaf n (i * j))) : Prop :=
  (∀ (d : i.I) (z : C d), f ⁻¹' principal d z = pullOpen j d z) ∧
    ∀ y : Fibre (i * j), ∃ (φ : At (f y) →+* At y) (hφ : ∀ r, φ ((f y).scalar r) = y.scalar r),
      GermMap.induced f a y = liftStalk n φ hφ

def Dies {q : ℕ} (x : (additiveSheaf n i).H q) : Prop :=
  ∃ (j : Model π) (f : TopCat.of (Fibre (i * j)) ⟶ TopCat.of (Fibre i))
    (a : additiveSheaf n i ⟶ (push f).obj (additiveSheaf n (i * j))),
      ProductMap n j f a ∧ whole f a q x = 0

theorem principal_ext {x y : Fibre i}
    (h : ∀ (d : i.I) (z : C d), x ∈ principal d z ↔ y ∈ principal d z) : x = y := by
  obtain ⟨d, hd⟩ := x.cover
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ((mem_principal_one y d).mp
    ((h d 1).mp ((mem_principal_one x d).mpr hd)))
  have he : p = q := by
    apply PrimeSpectrum.ext
    ext z
    exact not_iff_not.mp ⟨fun hn ↦ not_mem ((h d z).mp ⟨p, hp, hn⟩) hq,
      fun hn ↦ not_mem ((h d z).mpr ⟨q, hq, hn⟩) hp⟩
  subst q
  exact ext_of_coord hp hq

def constant (a : R) (U : Opens (Fibre i)) : sections n U := by
  refine ⟨fun y ↦ quotient n y.val (y.val.scalar a), fun x ↦ ?_⟩
  obtain ⟨d, hd⟩ := x.val.cover
  refine ⟨U ⊓ chartOpen d 1, ⟨x.property, (mem_principal_one ..).mpr hd⟩,
    homOfLE inf_le_left, d, algebraMap R (C d) a, 1, fun y ↦ ⟨y.property.2, ?_⟩⟩
  rw [map_one, one_mul, atMod_base]
  rfl

def multiply (i : Model π) (r : R) : additiveSheaf n i ⟶ additiveSheaf n i where
  hom :=
    { app := fun U ↦ AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (constant n r U.unop))
      naturality := fun _ _ _ ↦ rfl }

def constantClass (i : Model π) (r : R) : (additiveSheaf n i).H 0 :=
  (Sheaf.H.equiv₀ (additiveSheaf n i) Limits.isTerminalTop).symm
    (constant n r (⊤ : Opens (Fibre i)))

variable [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    (hπ : IsPseudoUniformizer (π : B)) (ho : IsOpen (R : Set B))

abbrev restrictMap (e : j ≤ i) : additiveSheaf n i ⟶
    (push (step hπ ho e)).obj (additiveSheaf n j) :=
  (coefficients hπ ho n).a (i := OrderDual.toDual i) (j := OrderDual.toDual j) e

theorem productMap (i j : Model π) :
    ProductMap n j (step hπ ho (Model.le_left i j))
      (restrictMap n hπ ho (Model.le_left i j)) :=
  ⟨transition_principal hπ ho j, fun y ↦ ⟨_, transitionAt_scalar hπ ho (Model.le_left i j) y,
    coefficients_induced hπ ho n (Model.le_left i j) y⟩⟩

include hπ ho in
theorem dies_iff {q : ℕ} (x : (additiveSheaf n i).H q) :
    Dies n x ↔ ∃ (j : Model π) (e : j ≤ i), whole _ (restrictMap n hπ ho e) q x = 0 := by
  constructor
  · rintro ⟨j, f, a, ⟨h, h'⟩, hz⟩
    let e := Model.le_left i j
    have he : f = step hπ ho e := by
      apply TopCat.ext
      intro y
      apply principal_ext
      exact fun d z ↦ Set.ext_iff.mp ((h d z).trans (transition_principal hπ ho j d z).symm) y
    subst f
    have ha : a = restrictMap n hπ ho e := by
      apply GermMap.induced_ext
      intro y
      obtain ⟨φ, hφ, hm⟩ := h' y
      have hu : φ = transitionAt hπ ho e y :=
        at_unique _ y.scalar (regular_below hπ ho e y
          (Option.isSome_iff_exists.mpr ⟨_, coord_pivot _⟩)) _ _ hφ (transitionAt_scalar hπ ho e y)
      subst φ
      exact hm.trans (coefficients_induced hπ ho n e y).symm
    subst a
    exact ⟨_, e, hz⟩
  rintro ⟨k, ⟨j, rfl⟩, h⟩
  exact ⟨j, _, _, productMap n hπ ho i j, h⟩

end ScottishThirtyNine.Charts.Center.Fibre
end
