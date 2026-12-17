module

public import LocalPerfectoid.Questions.Q18.Reconstruct
public import Mathlib.CategoryTheory.Functor.TypeValuedFlat
public import Mathlib.CategoryTheory.Sites.JointlySurjective
public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.EpiMono

/-! # The site defined by a fibre functor, and monodromy on stalks -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.FibreSite

open CategoryTheory Limits PreGaloisCategory Opposite Topology Filter

variable {C : Type 1} [Category.{0} C] (F : C ⥤ FintypeCat.{0})

/-- The topology in which covering families are jointly surjective
on the given fibre. -/
abbrev topology : GrothendieckTopology C :=
  (Types.jointlySurjectivePrecoverage.comap (F ⋙ forget _)).toGrothendieck

variable [HasFiniteLimits C] [PreservesFiniteLimits F]

theorem covers {U : C} (R : Sieve U) : R ∈ topology F U ↔
    ∀ x : F.obj U, ∃ (V : C) (f : V ⟶ U), R f ∧ x ∈ Set.range (F.map f) := by
  have : (Types.jointlySurjectivePrecoverage.comap (F ⋙ forget _)).IsStableUnderBaseChange :=
    isStableUnderBaseChange_comap_jointlySurjectivePrecoverage _ fun f g _ ↦
      (isIso_iff_bijective _).1 inferInstance |>.2
  rw [topology, Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition]
  constructor
  · rintro ⟨T, hT, hTR⟩ x
    obtain ⟨V, f, hf, hx⟩ := (Presieve.mem_comap_jointlySurjectivePrecoverage_iff _).mp hT x
    exact ⟨V, f, hTR _ _ hf, hx⟩
  · exact fun h ↦ ⟨_, (Presieve.mem_comap_jointlySurjectivePrecoverage_iff _).mpr h, le_rfl⟩

variable [EssentiallySmall.{0} C]

abbrev point : (topology F).Point.{0} where
  fiber := F ⋙ forget _
  isCofiltered := Functor.isCofiltered_elements _
  initiallySmall := initiallySmall_of_essentiallySmall _
  jointly_surjective R h x := by
    obtain ⟨V, f, hf, v, hv⟩ := (covers F R).mp h x
    exact ⟨V, f, hf, v, hv⟩

def translate (g : Aut F) : point F ⟶ point F :=
  ⟨Functor.whiskerRight g.asIso.hom (forget _)⟩

theorem translate_one : translate F 1 = 𝟙 (point F) := rfl

theorem translate_mul (g h : Aut F) :
    translate F (g * h) = translate F g ≫ translate F h := rfl

abbrev Stalk (P : Cᵒᵖ ⥤ AddCommGrpCat.{0}) :=
  (point F).presheafFiber.obj P

variable (P : Cᵒᵖ ⥤ AddCommGrpCat.{0})

def move (g : Aut F) : Stalk F P ⟶ Stalk F P :=
  (translate F g).presheafFiber.app P

theorem move_one : move F P 1 = 𝟙 _ := by
  rw [move, translate_one, GrothendieckTopology.Point.Hom.presheafFiber_id]; rfl

theorem move_mul (g h : Aut F) : move F P (g * h) = move F P h ≫ move F P g := by
  rw [move, translate_mul, GrothendieckTopology.Point.Hom.presheafFiber_comp]; rfl

def transport (g : Aut F) : Stalk F P ≃+ Stalk F P where
  toFun := move F P g
  invFun := move F P g⁻¹
  map_add' := map_add (move F P g).hom
  left_inv x := ConcreteCategory.congr_hom
    (show move F P g ≫ move F P g⁻¹ = 𝟙 _ by rw [← move_mul, inv_mul_cancel, move_one]) x
  right_inv x := ConcreteCategory.congr_hom
    (show move F P g⁻¹ ≫ move F P g = 𝟙 _ by rw [← move_mul, mul_inv_cancel, move_one]) x

theorem transport_one (x : Stalk F P) : transport F P 1 x = x :=
  ConcreteCategory.congr_hom (move_one F P) x

theorem transport_mul (g h : Aut F) (x : Stalk F P) :
    transport F P (g * h) x = transport F P g (transport F P h x) :=
  ConcreteCategory.congr_hom (move_mul F P g h) x

abbrev germ (U : C) (u : F.obj U) := (point F).toPresheafFiber U u P

theorem transport_germ (g : Aut F) (U : C) (u : F.obj U) (x : P.obj (op U)) :
    transport F P g (germ F P U u x) = germ F P U (g.asIso.hom.app U u) x := by
  change (translate F g).presheafFiber.app P ((point F).toPresheafFiber U u P x) = _
  exact ConcreteCategory.congr_hom ((point F).toPresheafFiber_presheafFiberDesc
    (P := P) _ _ U u) x

theorem orbit (g : Aut F) (x : Stalk F P) :
    ∀ᶠ h in 𝓝 g, transport F P h x = transport F P g x := by
  obtain ⟨U, u, v, rfl⟩ := (point F).toPresheafFiber_jointly_surjective (P := P) x
  have hc : Continuous fun a ↦ autEmbedding F a U :=
    (continuous_apply _).comp (autEmbedding_isClosedEmbedding F).continuous
  have he : ∀ᶠ h in 𝓝 g, autEmbedding F h U = autEmbedding F g U :=
    (hc.tendsto g).eventually ((isOpen_discrete _).mem_nhds (Set.mem_singleton _))
  filter_upwards [he] with h hh
  change transport F P h (germ F P U u v) = transport F P g (germ F P U u v)
  rw [transport_germ F P h U u v, transport_germ F P g U u v]
  exact congrArg (fun a : Aut (F.obj U) ↦ germ F P U (a.asIso.hom u) v) hh

abbrev Fibre (L : Sheaf (topology F) AddCommGrpCat.{0}) := Stalk F L.obj

abbrev ontoMap {L K : Sheaf (topology F) AddCommGrpCat.{0}} (f : L ⟶ K) :
    Fibre F L →+ Fibre F K := ((point F).sheafFiber.map f).hom

theorem onto {L K : Sheaf (topology F) AddCommGrpCat.{0}} (f : L ⟶ K) [Epi f] :
    Function.Surjective (ontoMap F f) :=
  (AddCommGrpCat.epi_iff_surjective ((point F).sheafFiber.map f)).mp inferInstance

theorem commute {L K : Sheaf (topology F) AddCommGrpCat.{0}} (f : L ⟶ K) (g : Aut F)
    (x : Fibre F L) :
    ontoMap F f (transport F L.obj g x) = transport F K.obj g (ontoMap F f x) :=
  (ConcreteCategory.congr_hom ((translate F g).sheafFiber.naturality f) x).symm

open Frames Matrix

/-- Integral monodromy and compatible coordinates, extracted from a tower of
abelian sheaves with epimorphic reduction maps and free finite fibres. -/
theorem local_system {p d : ℕ} [Fact p.Prime]
    (L : ℕ → Sheaf (topology F) AddCommGrpCat.{0}) (f : ∀ n, L (n + 1) ⟶ L n)
    [∀ n, Epi (f n)] (h : ∀ n, Nonempty (Vectors p d n ≃+ Fibre F (L n))) :
    ∃ (ρ : Aut F →* GL (Fin d) ℤ_[p]) (e : ∀ n, Vectors p d n ≃+ Fibre F (L n)),
      (∀ i j, Continuous fun g ↦ ρ g i j) ∧
      (∀ n g v, transport F (L n).obj g (e n v) = e n (act (reduce p d n (ρ g)) v)) ∧
      ∀ n v, ontoMap F (f n) (e (n + 1) v) = e n (modMap p n ∘ v) :=
  reconstruct (M := fun n ↦ ↥(Fibre F (L n))) (fun n ↦ transport F (L n).obj)
    (fun n ↦ transport_one F (L n).obj) (fun n ↦ transport_mul F (L n).obj)
    (fun n ↦ orbit F (L n).obj)
    (fun n ↦ ontoMap F (f n)) (fun n ↦ onto F (f n)) (fun n ↦ commute F (f n)) h

end ScottishEighteen.FibreSite
end
