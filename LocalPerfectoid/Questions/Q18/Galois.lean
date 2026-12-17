module
public import LocalPerfectoid.Questions.Q18.FrameSet
public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Category
public import Mathlib.CategoryTheory.Galois.Equivalence
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Geometric realization of finite frame sets over a connected affine scheme -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Frames
open TauCeti CategoryTheory AlgebraicGeometry Opposite PreGaloisCategory
open scoped FintypeCatDiscrete

section Algebra
open FiniteEtaleScheme

variable {R : CommRingCat.{0}} {A B : CommAlgCat.FiniteEtale.{0} R}

/-- An epimorphism in the Galois category gives a faithfully finite
étale map between the corresponding algebras, even for disconnected covers. -/
theorem faithfully_finite (f : A ⟶ B) [Epi f.op] :
    letI := f.hom.hom.toRingHom.toAlgebra
    Module.Finite A.obj B.obj ∧ Algebra.Etale A.obj B.obj ∧ Module.FaithfullyFlat A.obj B.obj := by
  let g := (spec R).map f.op
  have : Epi g := (spec R).map_epi _
  have hg : Surjective g.hom.left := (epi_iff_surjective g).mp inferInstance
  let a := specObjObjIso R A
  let b := specObjObjIso R B
  let u : CommRingCat.of A.obj ⟶ CommRingCat.of B.obj :=
    CommRingCat.ofHom f.hom.hom.toRingHom
  have he : g.hom.left ≫ a.hom.left = b.hom.left ≫ Spec.map u := by
    have h := congrArg Over.Hom.left (spec_map_hom_comp_specObjObjIso_hom R f)
    rw [Over.comp_left, Over.comp_left] at h
    exact h
  have e : Spec.map u = b.inv.left ≫ g.hom.left ≫ a.hom.left := by
    rw [he, ← Category.assoc, ← Over.comp_left, b.inv_hom_id, Over.id_left, Category.id_comp]
  have fin : IsFinite (Spec.map u) := by rw [e]; infer_instance
  have et : Etale (Spec.map u) := by rw [e]; infer_instance
  have sur : Surjective (Spec.map u) := by rw [e]; infer_instance
  let := f.hom.hom.toRingHom.toAlgebra
  have hu : Algebra.Etale A.obj B.obj := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp et)
  exact ⟨(IsFinite.SpecMap_iff u).mp fin, hu,
    Module.FaithfullyFlat.of_comap_surjective (Spec.map u).surjective⟩
end Algebra

section Realize
open FiniteEtaleScheme Matrix

variable {A Ω : Type} [CommRing A] [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))]

/-- The fibre functor equips a finite étale algebra with its geometric
fibre and the action of the fundamental group at x. -/
def equiv :
    (CommAlgCat.FiniteEtale.{0} A)ᵒᵖ ≌ ContAction FintypeCat.{0} (Aut (fiber x)) :=
  (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of A)).trans
    (functorToContAction (fiber x)).asEquivalence

variable {p d : ℕ} [Fact p.Prime]
    (ρ : Aut (fiber x) →* GL (Fin d) ℤ_[p])
    (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))

/-- Coordinate algebra of the full frame cover modulo p^(n+1). -/
def cover (n : ℕ) : CommAlgCat.FiniteEtale.{0} A :=
  ((equiv x).inverse.obj (action ρ hc n)).unop

def restriction (i j : ℕ) (h : i ≤ j) : cover x ρ hc i ⟶ cover x ρ hc j :=
  ((equiv x).inverse.map (transition ρ hc i j h)).unop

/-- The geometric fibre, as a finite continuous G-set, consists of
all frames with the monodromy action. -/
def frameIso (i : ℕ) :
    (equiv x).functor.obj (op (cover x ρ hc i)) ≅ action ρ hc i :=
  (equiv x).counitIso.app _

theorem frameIso_natural (i j : ℕ) (h : i ≤ j) :
    (equiv x).functor.map (restriction x ρ hc i j h).op ≫ (frameIso x ρ hc i).hom =
      (frameIso x ρ hc j).hom ≫ transition ρ hc i j h :=
  (equiv x).counitIso.hom.naturality _

instance (i j : ℕ) (h : i ≤ j) : Epi (restriction x ρ hc i j h).op :=
  (equiv x).inverse.map_epi (transition ρ hc i j h)

abbrev Ring (i : ℕ) := (cover x ρ hc i).obj

def map (i j : ℕ) (h : i ≤ j) : Ring x ρ hc i →+* Ring x ρ hc j :=
  (restriction x ρ hc i j h).hom.hom.toRingHom

theorem finite_etale (i j : ℕ) (h : i ≤ j) :
    letI := (map x ρ hc i j h).toAlgebra
    Module.Finite (Ring x ρ hc i) (Ring x ρ hc j) ∧
    Algebra.Etale (Ring x ρ hc i) (Ring x ρ hc j) ∧
    Module.FaithfullyFlat (Ring x ρ hc i) (Ring x ρ hc j) :=
  faithfully_finite (R := CommRingCat.of A) (restriction x ρ hc i j h)

theorem map_id (i : ℕ) : map x ρ hc i i le_rfl = RingHom.id _ := by
  have e : restriction x ρ hc i i le_rfl = 𝟙 _ := by
    unfold restriction
    rw [transition_id, CategoryTheory.Functor.map_id]
    rfl
  unfold map
  rw [e]
  rfl

theorem map_comp {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    (map x ρ hc j k h').comp (map x ρ hc i j h) =
      map x ρ hc i k (h.trans h') := by
  have e : restriction x ρ hc i k (h.trans h') =
      restriction x ρ hc i j h ≫ restriction x ρ hc j k h' := by
    unfold restriction
    rw [← transition_comp _ _ h h', Functor.map_comp]
    rfl
  unfold map
  rw [e]
  rfl

instance system : DirectedSystem (fun i ↦ ↥(Ring x ρ hc i)) (map x ρ hc · · ·) where
  map_self i a := DFunLike.congr_fun (map_id x ρ hc i) a
  map_map _ _ _ h h' a := DFunLike.congr_fun (map_comp x ρ hc h h') a

theorem scalar (i j : ℕ) (h : i ≤ j) (a : A) :
    map x ρ hc i j h (algebraMap A (Ring x ρ hc i) a) = algebraMap A (Ring x ρ hc j) a :=
  (restriction x ρ hc i j h).hom.hom.commutes a

end Realize

end ScottishEighteen.Frames
end
