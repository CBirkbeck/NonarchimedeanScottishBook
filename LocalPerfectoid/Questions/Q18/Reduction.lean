module
public import LocalPerfectoid.Questions.Q18.FrameLifts
public import LocalPerfectoid.Questions.Q18.LocalLifts

/-! # Transition maps of finite free analytic local systems -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open Frames

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {U V W X Y Z : Etale S} {P : (Etale S)ᵒᵖ ⥤ Type}

variable {L K : AbSheaf (S := S)} {M N : Type} [AddCommGroup M] [AddCommGroup N]

theorem fibreMap_pull (f : L ⟶ K) (e : Trivialization L U M) (g : Trivialization K U N)
    (a : V ⟶ U) (x : (space V).obj) (v : M) :
    fibreMap f (e.pull a) (g.pull a) x v = fibreMap f e g (base a x) v := by
  change g.coordinates (𝟙 V ≫ a) (f.hom.app (op V) (e.sectionMap (𝟙 V ≫ a) v)) x =
    g.coordinates (𝟙 U) (f.hom.app (op U) (e.sectionMap (𝟙 U) v)) (base a x)
  rw [show 𝟙 V ≫ a = a ≫ 𝟙 U by simp, ← e.section_natural,
    ← AddCommGrpCat.comp_apply, f.hom.naturality, AddCommGrpCat.comp_apply, g.natural]

theorem fibreMap_applyOn (f : L ⟶ K) (e : Trivialization L U M) (g : Trivialization K U N)
    (a : V ⟶ U) (x : (space V).obj) (w : Sections L V) :
    fibreMap f e g (base a x) (e.coordinates a w x) =
      g.coordinates a (f.hom.app (op V) w) x := by
  have h := apply_fibreMap f (e.pull a) (g.pull a) x w
  rw [fibreMap_pull] at h
  change fibreMap f e g (base a x) (e.coordinates (𝟙 V ≫ a) w x) =
    g.coordinates (𝟙 V ≫ a) (f.hom.app (op V) w) x at h
  rwa [Category.id_comp] at h

theorem fibreMap_constant [Finite M] (f : L ⟶ K)
    (e : Trivialization L U M) (g : Trivialization K U N) (x : (space U).obj) :
    ∃ (Y : Etale S) (i : Y ⟶ U) (y : (space Y).obj), base i y = x ∧
      ∀ z : (space Y).obj, fibreMap f (e.pull i) (g.pull i) z = fibreMap f e g x := by
  let O : Opens (space U).obj := ⟨⋂ m, {y | fibreMap f e g y m = fibreMap f e g x m},
    isOpen_iInter_of_finite fun m ↦
      (g.coordinates (𝟙 U)
      (f.hom.app (op U) (e.sectionMap (𝟙 U) m))).isLocallyConstant.isOpen_fiber _⟩
  let i := inc U O
  let y : (space (sub U O)).obj := ⟨x, Set.mem_iInter.mpr fun m ↦ rfl⟩
  refine ⟨sub U O, i, y, ofRestrict_base_apply _ _ _, ?_⟩
  intro z
  apply AddMonoidHom.ext
  intro m
  rw [fibreMap_pull]
  have h : base i z ∈ O := (range_inc U O).le (Set.mem_range_self _)
  exact Set.mem_iInter.mp h m

variable {p d n : ℕ}

/-- The transition is coefficient reduction in suitable trivializations on U,
in the sense of equality on all further tests. -/
def Reduction (f : L ⟶ K) (p d n : ℕ) (U : Etale S) : Prop :=
  ∃ (e : Trivialization L U (Vectors p d (n + 1))) (g : Trivialization K U (Vectors p d n)),
    ∀ ⦃V : Etale S⦄ (a : V ⟶ U) (w : Sections L V) (x : (space V).obj),
      g.coordinates a (f.hom.app (op V) w) x = modMap p n ∘ e.coordinates a w x

def LocalReduction (f : L ⟶ K) (p d n : ℕ) : Prop :=
  ∀ x : (overBase S).obj, ∃ (Y : Etale S) (y : (space Y).obj),
    Y.obj.hom.hom.base y = x ∧ Reduction f p d n Y

/-- Simultaneous reduction coordinates lift arbitrary sections on the test. -/
theorem Reduction.surjective {f : L ⟶ K} (h : Reduction f p d n U) :
    Function.Surjective (f.hom.app (op U)) := by
  obtain ⟨e, g, he⟩ := h
  choose l hl using ZMod.ringHom_surjective (modMap p n)
  intro z
  let v := LocallyConstant.map (fun m ↦ l ∘ m) (g.coordinates (𝟙 U) z)
  refine ⟨(e.coordinates (𝟙 U)).symm v, (g.coordinates (𝟙 U)).injective ?_⟩
  refine LocallyConstant.ext fun x ↦ ?_
  rw [he, AddEquiv.apply_symm_apply]
  exact funext fun _ ↦ hl _

variable [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] [Fact p.Prime]

theorem reduction_at (h : FiniteLocal L (Vectors p d (n + 1))) (h' : FiniteLocal K (Vectors p d n))
    (f : L ⟶ K) (hf : HasLocalLifts f) (U : Etale S) (u : (space U).obj) :
    ∃ (T : Etale S) (a : T ⟶ U) (x : (space T).obj), base a x = u ∧ Reduction f p d n T := by
  obtain ⟨V, a, v, hv, ⟨e⟩⟩ := trivial_at h U u
  obtain ⟨Y, c, y, hy, ⟨g⟩⟩ := trivial_at h' V v
  obtain ⟨T, i, t, ht, hi⟩ := fibreMap_constant f (e.pull c) g y
  obtain ⟨m, hm⟩ := matrix_of_surjection (modMap p n) (fibreMap f (e.pull c) g y)
    (fibreMap_surjective f hf _ _ _)
  refine ⟨T, i ≫ c ≫ a, t, ?_, (e.pull c).pull i, relabel (g.pull i) (act m).symm, ?_⟩
  · rw [base_apply, ht, base_apply, hy, hv]
  intro Z b w z
  change (act m).symm ((g.pull i).coordinates b (f.hom.app (op Z) w) z) = _
  rw [← fibreMap_applyOn f ((e.pull c).pull i) (g.pull i), hi, hm, AddEquiv.symm_apply_apply]

omit [Fact p.Prime] [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] in
/-- Reduction coordinates are preserved by arbitrary base restrictions. -/
theorem Reduction.pull {f : L ⟶ K} (h : Reduction f p d n U) (a : V ⟶ U) :
    Reduction f p d n V := by
  obtain ⟨e, g, he⟩ := h
  exact ⟨e.pull a, g.pull a, fun _ b ↦ he (b ≫ a)⟩

omit [Fact p.Prime] [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] in
theorem LocalReduction.surjective {f : L ⟶ K} (h : LocalReduction f p d n) :
    Sheaf.IsLocallySurjective f := by
  let X := object (idEtale S)
  let a (U : Etale S) : U ⟶ X := over U.obj.hom (Category.comp_id _)
  let D : Sieve X := { arrows := fun V _ ↦ Reduction f p d n V
                       downward_closed := fun h b ↦ h.pull b }
  have hc : D ∈ etaleSite S X := by
    choose Y y hy he using h
    have hc : Sieve.ofArrows Y (fun x ↦ a (Y x)) ∈ etaleSite S X := by
      apply Precoverage.generate_mem_toGrothendieck
      rw [Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff]
      exact fun u ↦ ⟨u, y u, hy u⟩
    refine (etaleSite S).superset_covering ((Sieve.generate_le_iff _ _).mpr ?_) hc
    rintro W b ⟨u⟩
    exact he u
  constructor
  intro U z
  refine (etaleSite S).superset_covering ?_ ((etaleSite S).pullback_stable (a U) hc)
  intro V i hi
  exact (show Reduction f p d n V from hi).surjective _

theorem lifts_iff_reduction
    (h : FiniteLocal L (Vectors p d (n + 1))) (h' : FiniteLocal K (Vectors p d n))
    (f : L ⟶ K) : HasLocalLifts f ↔ LocalReduction f p d n := by
  constructor
  · intro hf x
    exact reduction_at h h' f hf (object (idEtale S)) x |>.imp fun T ht ↦ by
      obtain ⟨a, t, he, ht⟩ := ht
      refine ⟨t, ?_, ht⟩
      have e : adic a = T.obj.hom := (Category.comp_id _).symm.trans (Over.w a.hom)
      rw [← e]
      exact he
  · intro hf
    have := hf.surjective
    exact hasLocalLifts f

theorem lifts_iff_locallySurjective
    (h : FiniteLocal L (Vectors p d (n + 1))) (h' : FiniteLocal K (Vectors p d n))
    (f : L ⟶ K) : HasLocalLifts f ↔ Sheaf.IsLocallySurjective f :=
  ⟨fun hf ↦ ((lifts_iff_reduction h h' f).mp hf).surjective, fun _ ↦ hasLocalLifts f⟩

end ScottishEighteen.Affinoid.Site
end
