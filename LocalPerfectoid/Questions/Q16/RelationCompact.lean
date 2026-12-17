module

public import LocalPerfectoid.Questions.Q16.AffFibres

/-! # Simultaneous comparison of two pairs of affine maps

The fibre product enforces the first equation. A radical closed
quotient cuts out the second. We retain the point image of every
test solution, which suffices for compactness arguments.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti TauCeti.Huber TauCeti.AdicSpace TauCeti.ValuationSpectrum CategoryTheory

variable {p : ℕ} [Fact p.Prime] {X Y Z : Aff p}

def pullRing (f : X ⟶ Y) : Y.R →+* X.R :=
  (ofPairHomEquiv Y.sheafy X.sheafy f).toRingHom

theorem pullRing_injective : Function.Injective (pullRing (X := X) (Y := Y)) := by
  intro f g h
  exact (ofPairHomEquiv Y.sheafy X.sheafy).injective (Pair.Hom.ext h)

theorem pullRing_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullRing (f ≫ g) = (pullRing f).comp (pullRing g) := by
  change (ofPairHomEquiv Z.sheafy X.sheafy ((Perf.forget p).map f ≫
    (Perf.forget p).map g)).toRingHom = _
  erw [ofPairHomEquiv_comp Z.sheafy Y.sheafy X.sheafy, Pair.Hom.toRingHom_comp]
  rfl

theorem pullRing_supp (f : X ⟶ Y) (x) (a : Y.R) :
    a ∈ (affPoints Y (ptMap f x)).val.supp ↔ pullRing f a ∈ (affPoints X x).val.supp := by
  let φ := ofPairHomEquiv Y.sheafy X.sheafy ((Perf.forget p).map f)
  have he : affPoints Y (ptMap f x) = φ.spaComap (affPoints X x) := by
    have h := ofPairHomeomorph_comapOfPair_apply Y.sheafy X.sheafy φ x
    dsimp only [φ] at h
    erw [comapOfPair_ofPairHomEquiv] at h
    exact h
  rw [he, Pair.Hom.spaComap_val, supp_comap, Ideal.mem_comap]
  rfl

theorem equal_points (a b : X ⟶ Y) :
    ∃ (W : Aff p) (i : W ⟶ X), i ≫ a = i ≫ b ∧
      ∀ (V : Aff p) (f : V ⟶ X), f ≫ a = f ≫ b → Set.range (ptMap f) ⊆ Set.range (ptMap i) := by
  let D : Set ((underlying p).obj X) := {x | ∀ y : Y.R,
    pullRing a y - pullRing b y ∈ (affPoints X x).val.supp}
  obtain ⟨W, i, hi, _, hk⟩ := support_kernel X D
  refine ⟨W, i, pullRing_injective ?_, ?_⟩
  · rw [pullRing_comp, pullRing_comp]
    apply RingHom.ext
    intro y
    exact sub_eq_zero.mp ((map_sub (pullRing i) _ _).symm.trans (hk _ (fun x hx ↦ hx y)))
  · rintro V f h _ ⟨x, rfl⟩
    apply hi
    intro y
    have he := congrArg pullRing h
    rw [pullRing_comp, pullRing_comp] at he
    erw [pullRing_supp, map_sub, sub_eq_zero.mpr (RingHom.congr_fun he y)]
    exact Ideal.zero_mem _

theorem simultaneous {A B : Aff p} (a : X ⟶ A) (b : X ⟶ B) (s : Y ⟶ A) (t : Y ⟶ B) :
    ∃ (W : Aff p) (i : W ⟶ X) (j : W ⟶ Y), i ≫ a = j ≫ s ∧ i ≫ b = j ≫ t ∧
      ∀ (V : Aff p) (f : V ⟶ X) (g : V ⟶ Y), f ≫ a = g ≫ s → f ≫ b = g ≫ t →
        Set.range (ptMap f) ⊆ Set.range (ptMap i) := by
  obtain ⟨D, u, v, sq, _⟩ := fibre A X Y a s
  obtain ⟨W, h, hh, hcov⟩ := equal_points (u ≫ b) (v ≫ t)
  have hs : u ≫ a = v ≫ s := sq.w
  refine ⟨W, h ≫ u, h ≫ v, by rw [Category.assoc, Category.assoc, hs],
    by rw [Category.assoc, Category.assoc, hh], ?_⟩
  intro V f g h₁ h₂
  have e : (Perf.forget p).map f ≫ (Perf.forget p).map a =
      (Perf.forget p).map g ≫ (Perf.forget p).map s := h₁
  let k : V ⟶ D := sq.lift _ _ e
  have hk : k ≫ u = f := sq.lift_fst _ _ _
  have hk' : k ≫ v = g := sq.lift_snd _ _ _
  have hk'' : k ≫ u ≫ b = k ≫ v ≫ t := by
    rw [← Category.assoc, ← Category.assoc, hk, hk', h₂]
  rw [← hk]
  rintro _ ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := hcov V k hk'' ⟨z, rfl⟩
  exact ⟨w, congrArg (ptMap u) hw⟩

end ScottishSixteen.Support.Perf
end
