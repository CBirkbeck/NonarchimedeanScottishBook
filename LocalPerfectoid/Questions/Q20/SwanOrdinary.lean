module
public import LocalPerfectoid.Questions.Q20.SwanComparison
public import LocalPerfectoid.Questions.Q20.OrdinaryCharacteristic
public import LocalPerfectoid.Questions.Q20.SwanLimit

/-! # Perfectoidness in the Hausdorff finite module topology -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Filter Topology Function TauCeti TauCeti.Huber TauCeti.Perfectoid UniformSpace
open scoped Uniformity
set_option maxHeartbeats 1600000

variable (p : ℕ) [Fact p.Prime]
    {A B E : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A] [CommRing B] [Algebra A B] [Module.Finite A B]
    {w : powerBoundedSubring A}

variable [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B]
    [IsModuleTopology A B] [T2Space B]

omit [T2Space A] [IsTopologicalRing B] [IsTateRing B] in
include A in
theorem module_complete : CompleteSpace B := by
  have ht : @T2Space B (moduleTopology A B) := by
    rw [←eq_moduleTopology A B]
    infer_instance
  exact ((isNaturallyComplete_iff (A := A) (M := B)).mp
    (isNaturallyComplete_iff_t2Space.mpr ht)).1

section
variable [CompleteSpace B]
    [CommRing E] [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E]
    [IsTateRing E] [CompleteSpace E] [T2Space E] [IsPerfectoidTateRing p E]

include p in
/-- The uniform completion is already attained, with its topology. -/
theorem comparison (hw : IsPseudoUniformizer (w:A)) (hs : SwanSeminormal B)
    (f : B →+* E) (hd : DenseRange f)
    (hb : ((𝓝 (0:E)).comap f).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ (awayNhd (parameter B w) B n : Set B))) :
    ∃ e : B ≃+* E, (e : B → E) = f ∧ Continuous e ∧ Continuous e.symm := by
  have : IsUniform E := IsPerfectoidTateRing.isUniform p
  have : IsReduced E := IsPerfectoidTateRing.isReduced p
  have := reduced_of_swan hs
  have hf := continuous_comparison hw f hb
  have hi := faithful p (continuous_algebraMap A B) hw f hb
  have hc := conductor_closed f hf hi (conductor_root f hi hs)
  have ho := surjective p (continuous_algebraMap A B) hw f hf hd hb
    (radical_conductor f hi hs) hc
  let e : B ≃+* E := RingEquiv.ofBijective f ⟨hi,ho⟩
  refine ⟨e,rfl,hf,?_⟩
  have : (𝓤 E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let := f.toAlgebra
  let : ContinuousConstSMul B E := ⟨fun b ↦ (continuous_const (y := f b)).mul continuous_id⟩
  exact e.toEquiv.continuous_symm_iff.mpr
    ((Algebra.linearMap B E).isOpenMap_of_isTateRing ho hf.continuousAt)

include A in
/-- The finite Hausdorff algebra itself is perfectoid for the module topology. -/
theorem perfectoid (hs : SwanSeminormal B) : IsPerfectoidTateRing p B := by
  obtain ⟨v,hv⟩ := exists_parameter A
  obtain ⟨T,_,_,_,_,_,_,_,_,f,hd,hb⟩ := model p hv hs
  obtain ⟨e,_,he,he'⟩ := comparison p hv hs f hd hb
  exact IsPerfectoidTateRing.of_ringEquiv e.symm he' he

end

/-- Swan seminormality characterizes perfectoidness in the finite
Hausdorff case. Completeness of this topology follows from finiteness. -/
theorem perfectoid_iff :
    let := module_complete (A := A) (B := B)
    IsPerfectoidTateRing p B ↔ SwanSeminormal B := by
  let := module_complete (A := A) (B := B)
  exact ⟨fun _ ↦ Laurent.perfectoid_swan (p:=p),perfectoid (A := A) p⟩

end ScottishTwenty.Ordinary
end
