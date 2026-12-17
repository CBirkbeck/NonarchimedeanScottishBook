module
public import Mathlib.CategoryTheory.Galois.Equivalence
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
public import Mathlib.NumberTheory.Padics.RingHoms

/-! # Finite frames of a continuous p-adic representation

Use the full frame torsor, including its possibly disconnected components.
The transition maps are surjective, with no image assumptions on monodromy.
-/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Frames
open CategoryTheory Matrix Topology Filter
open scoped FintypeCatDiscrete

variable {p d : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
    (ρ : G →* GL (Fin d) ℤ_[p])
    (hc : ∀ i j, Continuous (fun g ↦ (ρ g : Matrix (Fin d) (Fin d) ℤ_[p]) i j))

abbrev BasisSet (p d n : ℕ) := GL (Fin d) (ZMod (p ^ (n + 1)))

def reduce (p d n : ℕ) [Fact p.Prime] :
    GL (Fin d) ℤ_[p] →* BasisSet p d n := GeneralLinearGroup.map (PadicInt.toZModPow _)

def project (p d i j : ℕ) (h : i ≤ j) : BasisSet p d j →* BasisSet p d i :=
  GeneralLinearGroup.map (ZMod.castHom (pow_dvd_pow p (Nat.succ_le_succ h)) _)

theorem project_reduce {i j : ℕ} (h : i ≤ j) (x : GL (Fin d) ℤ_[p]) :
    project p d i j h (reduce p d j x) = reduce p d i x := by
  unfold project reduce
  rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
    PadicInt.zmod_cast_comp_toZModPow _ _ (Nat.succ_le_succ h)]

theorem reduce_surjective (p d n : ℕ) [hp : Fact p.Prime] :
    Function.Surjective (reduce p d n) := by
  let f : ℤ_[p] →+* ZMod (p ^ (n + 1)) := PadicInt.toZModPow _
  have hs := ZMod.ringHom_surjective f
  have : Nontrivial (ZMod (p ^ (n + 1))) :=
    ZMod.nontrivial_iff.mpr (one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero n)).ne'
  have : IsLocalHom f := IsLocalHom.of_surjective f hs
  exact GeneralLinearGroup.map_surjective f hs

include hp in
theorem project_surjective (d : ℕ) {i j : ℕ} (h : i ≤ j) :
    Function.Surjective (project p d i j h) := by
  intro a
  obtain ⟨x, rfl⟩ := reduce_surjective p d i a
  exact ⟨_, project_reduce h x⟩

include hc in
theorem locally_constant (n : ℕ) (g : G) :
    ∀ᶠ x in 𝓝 g, reduce p d n (ρ x) = reduce p d n (ρ g) := by
  let r := (p : ℝ) ^ (-((n + 1 : ℕ) : ℤ))
  have hr : 0 < r := by
    have h : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
    exact zpow_pos h _
  have h : ∀ᶠ x in 𝓝 g, ∀ i j : Fin d, dist (ρ x i j) (ρ g i j) < r :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      ((hc i j).tendsto g).eventually (Metric.ball_mem_nhds _ hr)
  refine h.mono fun x hx ↦ GeneralLinearGroup.ext fun i j ↦ ?_
  change PadicInt.toZModPow (n + 1) (ρ x i j) = PadicInt.toZModPow (n + 1) (ρ g i j)
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
  exact (hx i j).le

def frameAction (n : ℕ) : Action FintypeCat G := by
  letI := MulAction.compHom (BasisSet p d n) ((reduce p d n).comp ρ)
  exact Action.FintypeCat.ofMulAction G (FintypeCat.of (BasisSet p d n))

def action (_hc : ∀ i j, Continuous (fun g ↦ ρ g i j)) (n : ℕ) :
    ContAction FintypeCat.{0} G := by
  refine ⟨frameAction ρ n, ?_⟩
  let Y : TopCat := (forget₂ _ TopCat).obj (frameAction ρ n)
  apply (Action.isContinuous_def _).mpr
  apply continuous_iff_continuousAt.mpr
  intro x
  rcases x with ⟨g, b⟩
  have h₂ : ∀ᶠ y : G × Y in 𝓝 (g, b), y.2 = b := by
    have : DiscreteTopology Y := ⟨rfl⟩
    have hs : Tendsto Prod.snd (𝓝 ((g, b) : G × Y)) (𝓝 (b : Y)) := continuous_snd.continuousAt
    exact hs.eventually (show ∀ᶠ y : Y in 𝓝 (b : Y), y = b from
      (isOpen_discrete ({b} : Set Y)).mem_nhds (Set.mem_singleton b))
  have h₁ : ∀ᶠ y : G × Y in 𝓝 (g, b), reduce p d n (ρ y.1) = reduce p d n (ρ g) :=
    (show Tendsto Prod.fst (𝓝 ((g, b) : G × Y)) (𝓝 g) from
      continuous_fst.continuousAt).eventually (locally_constant ρ _hc n g)
  apply tendsto_const_nhds.congr'
  filter_upwards [h₁, h₂] with y hy he
  rw [he]
  change reduce p d n (ρ g) * (show BasisSet p d n from b) =
    reduce p d n (ρ y.1) * (show BasisSet p d n from b)
  rw [hy]

def transition (i j : ℕ) (h : i ≤ j) : action ρ hc j ⟶ action ρ hc i := by
  refine ObjectProperty.homMk (Action.Hom.mk (FintypeCat.homMk (project p d i j h)) ?_)
  intro g
  apply FintypeCat.hom_ext
  intro b
  change BasisSet p d j at b
  change project p d i j h (reduce p d j (ρ g) * b) =
    reduce p d i (ρ g) * project p d i j h b
  rw [map_mul, project_reduce]

theorem transition_id (i : ℕ) : transition ρ hc i i le_rfl = 𝟙 _ := by
  apply InducedCategory.hom_ext
  apply Action.Hom.ext
  apply FintypeCat.hom_ext
  intro b
  change project p d i i le_rfl b = b
  obtain ⟨x, rfl⟩ := reduce_surjective p d i b
  exact project_reduce le_rfl x

theorem transition_comp {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    transition ρ hc j k h' ≫ transition ρ hc i j h = transition ρ hc i k (h.trans h') := by
  apply InducedCategory.hom_ext
  apply Action.Hom.ext
  apply FintypeCat.hom_ext
  intro b
  change project p d i j h (project p d j k h' b) = project p d i k (h.trans h') b
  obtain ⟨x, rfl⟩ := reduce_surjective p d k b
  rw [project_reduce, project_reduce, project_reduce]

instance transition_epi (i j : ℕ) (h : i ≤ j) : Epi (transition ρ hc i j h) := by
  constructor
  intro Z f g he
  apply InducedCategory.hom_ext
  apply Action.Hom.ext
  apply FintypeCat.hom_ext
  intro b
  obtain ⟨a, ha⟩ := project_surjective (p := p) d h b
  have eq : (transition ρ hc i j h).hom.hom a = b := ha
  rw [← eq]
  exact congrArg (fun m ↦ m.hom.hom a) he

end ScottishEighteen.Frames
end
