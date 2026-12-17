module

public import LocalPerfectoid.Questions.Q18.Surjection

/-! # Restriction to the finite étale site preserves surjections of split sheaves -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.FibreSite

open CategoryTheory Opposite Limits

variable {C : Type 1} [Category.{0} C] (F : C ⥤ FintypeCat.{0})
    [HasFiniteLimits C] [PreservesFiniteLimits F] [EssentiallySmall.{0} C]
    {L K : Sheaf (topology F) AddCommGrpCat.{0}}

theorem map_germ (f : L ⟶ K) (U : C) (u : F.obj U) (z : L.obj.obj (op U)) :
    ontoMap F f (germ F L.obj U u z) = germ F K.obj U u (f.hom.app (op U) z) :=
  (point F).toPresheafFiber_naturality_apply f.hom U u z

theorem epi_of_onto (f : L ⟶ K) (h : Function.Surjective (ontoMap F f)) : Epi f := by
  constructor
  intro D g k he
  have hstalk : (point F).sheafFiber.map f ≫ (point F).sheafFiber.map g =
      (point F).sheafFiber.map f ≫ (point F).sheafFiber.map k := by
    rw [← Functor.map_comp, ← Functor.map_comp, he]
  apply InducedCategory.hom_ext
  apply NatTrans.ext
  funext X
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro z
  apply sections_ext F D
  intro u
  rw [← map_germ, ← map_germ]
  obtain ⟨v, hv⟩ := h (germ F K.obj X.unop u z)
  rw [← hv]
  exact ConcreteCategory.congr_hom hstalk v

end ScottishEighteen.FibreSite

namespace ScottishEighteen.Affinoid

open TauCeti TauCeti.Huber CategoryTheory AlgebraicGeometry Opposite FibreSite

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A] {S : Pair A}
    {L K : AbSheaf (S := S)} {M N : Type} [AddCommGroup M] [AddCommGroup N]

/-- A sheaf split by a finite étale cover. A single nonempty member
of a trivializing finite étale family suffices on a connected base. -/
def SplitByFinite (L : AbSheaf (S := S)) (M : Type) [AddCommGroup M] : Prop :=
  ∃ T : Covers S, Nonempty T.obj.left.obj ∧ Nonempty (Trivialization L ((inclusion S).obj T) M)

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))]

theorem fibre_finite (h : SplitByFinite L M) :
    Nonempty (M ≃+ Fibre (geometricFibre S x) (onFinite x L)) := by
  obtain ⟨T, ht, ⟨e⟩⟩ := h
  obtain ⟨t⟩ := (inhabited_iff S x T).mpr ht
  exact ⟨fibreEquiv x e t⟩

/-- A map locally surjective in the full étale site remains an
epimorphism on the finite étale site for finite-étale-trivialized sheaves. -/
theorem epi_restrict (f : L ⟶ K) (hf : HasLocalLifts f) (hL : SplitByFinite L M)
    (hK : SplitByFinite K N) : Epi ((restrictSheaves S x).map f) := by
  obtain ⟨U, hu, ⟨e⟩⟩ := hL
  obtain ⟨V, hv, ⟨d⟩⟩ := hK
  obtain ⟨u⟩ := (inhabited_iff S x U).mpr hu
  obtain ⟨v⟩ := (inhabited_iff S x V).mpr hv
  obtain ⟨T, a, b, t, -, -, ht⟩ := lifts S x U V u v
  have : ConnectedSpace ((inclusion S).obj T).obj.left.obj := transitive_connected S x T t ht
  let e' := e.pull ((inclusion S).map a)
  let d' := d.pull ((inclusion S).map b)
  apply epi_of_onto (geometricFibre S x)
  intro z
  obtain ⟨m, rfl⟩ := fibre_surj x d' t z
  obtain ⟨w, hw⟩ := section_onto f hf e' d' (d'.sectionMap (𝟙 _) m)
  refine ⟨germ (geometricFibre S x) (onFinite x L).obj T t w, ?_⟩
  exact (map_germ (geometricFibre S x) ((restrictSheaves S x).map f) T t w).trans
    (congrArg (fun z ↦ germ (geometricFibre S x) (onFinite x K).obj T t z) hw)

end ScottishEighteen.Affinoid
end
