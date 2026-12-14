module
public import LocalPerfectoid.Questions.Q35.Problem35Definitions
public import LocalPerfectoid.Questions.Q35.GluedDisc
public import LocalPerfectoid.Questions.Q35.RankTransfer
public import LocalPerfectoid.Questions.Q35.RankCompletion
public import LocalPerfectoid.Questions.Q35.ConcreteObstructionEnd
public import LocalPerfectoid.Questions.Q35.ConcreteObstructionSchwarz
public import LocalPerfectoid.Shared.MixedVanishing

/-! # Negative answer to Scottish Book Problem 35

The source can be taken complete, Hausdorff and uniform. Already a
bijection on adic spectra together with the induced isomorphisms on
completed residue fields is impossible for a stably uniform target.
-/
@[expose] public section
namespace LocalPerfectoid.ScottishBook
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum UniformSpace Obstruction
open scoped LocalPerfectoid.ScottishBook.Obstruction.GluedDisc.Data
universe u

theorem problem35_of_discs {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [IsAlgClosed K] (d : GluedDisc.Data K) : NoStableReplacement.{u} := by
  let A := Completion d.A
  let P := Pair.powerBounded A
  refine ⟨A,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,P,inferInstance,?_⟩
  intro B _ _ _ _ _ Q f hbij he
  let i : d.A →+* A := Completion.coeRingHom
  have hi : Continuous i := Completion.continuous_coe _
  let g := f.toRingHom.comp i
  have hg : Continuous g := f.continuous_toRingHom.comp hi
  have ht := rankPreserving_of_residueIsos f hbij he (Units.map i.toMonoidHom d.u)
    (d.u_topNil.map hi)
  have hr : RankPreserving g d.u := RankPreserving.of_completion f.continuous_toRingHom ht
  obtain ⟨D⟩ := IsHuberRing.nonempty_pairOfDefinition (A := B)
  apply d.failure g hg D
  exact Branch.endpoint d.pos d.small
    (fun a h hh hz => a.schwarz d.pos d.small h hh hz) g hg hr d.u_topNil D

theorem problem35 : NoStableReplacement.{u} := by
  apply problem35_of_discs (GluedDisc.Data.ofAlgClosed ((3 : ℕ) : ℂ_[3]) _ (norm_p_Complex_lt_one 3))
  exact norm_pos_iff.mpr (by norm_num)

end LocalPerfectoid.ScottishBook
