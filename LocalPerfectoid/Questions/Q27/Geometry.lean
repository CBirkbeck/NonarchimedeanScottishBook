module
public import LocalPerfectoid.Questions.Q39.Clearing

/-! # Integral bounds on two rational opens -/

@[expose] public section
noncomputable section
namespace ScottishTwentySeven.Geometry
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open CategoryTheory TopologicalSpace UniformSpace Opposite ScottishThirtyNine.Charts
open scoped Classical

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [T0Space A] [CompleteSpace A] [IsTateRing A]
    (P : PairOfDefinition A)

local notation "O" => powerBoundedSubring A

abbrev Sec (U : Opens (spa O)) := (Integral.sections P O).obj (op U)

omit [IsUniformAddGroup A] [T0Space A] [CompleteSpace A] in
theorem pb {a : A} (h : a ∈ O) : IsPowerBounded a := mem_powerBoundedSubring.mp h

abbrev Plus (U : Opens (spa O)) :=
  presentationLimitPlusSubring (Aplus := O) (fun _ h ↦ pb h) P.le_powerBoundedSubring U

def g (U : Opens (spa O)) : A →+* Sec P U :=
  ((Integral.sections P O).map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp (Global.globalMap P O).hom

def restrict {U V : Opens (spa O)} (h : V ≤ U) : Sec P U →+* Sec P V :=
  ((Integral.sections P O).map (homOfLE h).op).hom

theorem on_g {U V : Opens (spa O)} (h : V ≤ U) (a : A) :
    restrict P h (g P U a) = g P V a :=
  Integral.res_scalar _ _

theorem g_mem (U : Opens (spa O)) {a : A} (ha : a ∈ O) : g P U a ∈ Plus P U :=
  Integral.scalar_mem _ _ _ ⟨a, ha⟩

omit [IsUniformAddGroup A] [T0Space A] [CompleteSpace A] in
theorem res_mem {U V : Opens (spa O)} (h : V ≤ U) {x : Sec P U} (hx : x ∈ Plus P U) :
    restrict P h x ∈ Plus P V :=
  presentationLimitPlusSubring_le_comap _ _ (homOfLE h).op hx

omit [IsUniformAddGroup A] [T0Space A] [CompleteSpace A] in
theorem quad_mem (U : Opens (spa O)) {x b : Sec P U} (hb : b ∈ Plus P U)
    (he : x ^ 2 = b * x) : x ∈ Plus P U := by
  rw [Plus, mem_presentationLimitPlusSubring_iff] at hb ⊢
  intro v hv
  specialize hb v hv
  let f := ((Integral.sections P O).germ U v hv).hom
  let w := (presentationLimitStalkValuation (Aplus := O) (fun _ h ↦ pb h)
    P.le_powerBoundedSubring v).valuation
  rw [← valuation_le_iff, map_one] at hb ⊢
  change w (f b) ≤ 1 at hb
  change w (f x) ≤ 1
  by_cases h : w (f x) = 0
  · exact h.trans_le zero_le_one
  apply le_trans _ hb
  apply le_of_mul_le_mul_right _ (pos_of_ne_zero h)
  rw [← sq, ← map_pow, ← map_pow, he, map_mul, map_mul]

theorem denominator (T : Finset A) (s : A) (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :
    IsUnit (g P (spaBasicOpen O T s) s) := by
  let S := Localization.Away s
  let d := P.hasDenominatorPower_of_isOpen_span T s S hT
  let p : P.Presentation := ⟨T, s, d⟩
  let := P.locUniformSpace T s S d
  have := P.isUniformAddGroup_locUniformSpace T s S d
  have := P.isTopologicalRing_locUniformSpace T s S d
  change IsUnit (Integral.scalar P (spaBasicOpen O p.num p.den) s)
  rw [← Integral.scalar_rational (fun _ h ↦ pb h) p hT]
  apply IsUnit.map
  rw [P.toCompletionLoc_apply]
  exact (IsLocalization.Away.algebraMap_isUnit (S := S) s).map Completion.coeRingHom

theorem g_of_le (U : Opens (spa O)) (a : A) (ha : ∀ v ∈ U, v.val.valuation a ≤ 1) :
    g P U a ∈ Plus P U := by
  rw [Plus, mem_presentationLimitPlusSubring_iff]
  intro v hv
  specialize ha v hv
  rw [← map_one v.val.valuation, valuation_le_iff,
    ← comap_presentationLimitGlobalGerm P O (fun _ h ↦ pb h) P.le_powerBoundedSubring v,
    comap_vle, map_one, presentationLimitGlobalGerm_def] at ha
  change (presentationLimitStalkValuation (Aplus := O) (fun _ h ↦ pb h)
    P.le_powerBoundedSubring v).toValuativeRel.vle
    ((Integral.sections P O).germ U v hv (Integral.scalar P U a)) 1
  rw [Integral.scalar, TopCat.Presheaf.germ_res_apply']
  exact ha

end ScottishTwentySeven.Geometry
end
