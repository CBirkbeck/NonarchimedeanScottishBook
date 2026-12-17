module
public import LocalPerfectoid.Questions.Q25.InvariantPaths
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.OpenImmersion
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.PairEquiv

/-! # Sampling and restricting an adic cone to a return chart -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Function Topology TopologicalSpace
open CategoryTheory PreAdicSpace ScottishTwentyOne.Tilde

variable {X U Y : PreAdicSpace.{0}}

/-- An adic cone inducing the path homeomorphism. -/
structure PathCone (F : X ⟶ X) (Y : PreAdicSpace.{0}) where
  level : ℕ → (Y ⟶ X)
  compat : ∀ i, level (i + 1) ≫ F = level i
  points : Y ≃ₜ Paths F.base
  at_level : ∀ y i, (points y).val i = (level i).base y

def iterateMap (F : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 _
  | n + 1 => F ≫ iterateMap F n

theorem iterate_base (F : X ⟶ X) (n : ℕ) (x : X) :
    (iterateMap F n).base x = (F.base)^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterateMap, Function.iterate_succ_apply]
    exact ih _

namespace PathCone

variable {F : X ⟶ X} (T : PathCone F Y)

theorem advance (i k : ℕ) : T.level (i + k) ≫ iterateMap F k = T.level i := by
  induction k with
  | zero => rw [iterateMap, Category.comp_id, Nat.add_zero]
  | succ k ih => rw [iterateMap, ← Category.assoc, Nat.add_succ, T.compat, ih]

variable {G : U ⟶ U} (j : U ⟶ X) [IsOpenImmersion j]

def above : Opens Y := (Opens.map (T.level 0).base).obj
  ⟨Set.range j.base, j.isOpenEmbedding.isOpenMap.isOpen_range⟩

theorem mem_above {y : Y} : y ∈ T.above j ↔ (T.level 0).base y ∈ Set.range j.base :=
  Iff.rfl

/-- A completely invariant open for an iterate gives an actual adic cone on
the corresponding open of the given model. It retains precisely the levels
divisible by the period. -/
theorem restrict_return (m : ℕ) (hm : 0 < m)
    (hc : j ≫ iterateMap F m = G ≫ j)
    (hb : ∀ x, (iterateMap F m).base x ∈ Set.range j.base → x ∈ Set.range j.base) :
    ∃ H : PathCone G (Y.restrict (T.above j).isOpenEmbedding),
      ∀ i, H.level i ≫ j = Y.ofRestrict (T.above j).isOpenEmbedding ≫ T.level (m * i) := by
  obtain ⟨s, hs⟩ := sample F.base F.base.hom.continuous m hm
  let E := T.points.trans s
  have he (y : Y) (i : ℕ) : (E y).val i = (T.level (m * i)).base y :=
    (hs _ i).trans (T.at_level _ _)
  have h₀ (y : Y) : (E y).val 0 = (T.level 0).base y := by simpa using he y 0
  have hbt (x) (hx : (F.base)^[m] x ∈ Set.range j.base) : x ∈ Set.range j.base :=
    hb x (by rw [iterate_base]; exact hx)
  have hct (x : U) : (F.base)^[m] (j.base x) = j.base (G.base x) :=
    (iterate_base F m (j.base x)).symm.trans (congrArg (fun g ↦ g.base x) hc)
  obtain ⟨e, h⟩ := path_restrict _ G.base j.base j.isOpenEmbedding.isEmbedding hct hbt E
  have hz : {y : Y | (E y).val 0 ∈ Set.range j.base} = (T.above j : Set Y) := by
    ext y
    rw [Set.mem_ofPred_eq, h₀]
    exact Iff.rfl
  let e' := (Homeomorph.setCongr hz.symm).trans e
  let k := Y.ofRestrict (T.above j).isOpenEmbedding
  have he' (y : Y.restrict (T.above j).isOpenEmbedding) (i : ℕ) :
      j.base ((e' y).val i) = (k ≫ T.level (m * i)).base y :=
    (h _ i).trans (he (k.base y) i)
  have hs' (i : ℕ) : Set.range (k ≫ T.level (m * i)).base ⊆ Set.range j.base := by
    rintro _ ⟨y, rfl⟩
    exact ⟨_, he' y i⟩
  let L (i) := IsOpenImmersion.lift j _ (hs' i)
  have hL (i) : L i ≫ j = k ≫ T.level (m * i) := IsOpenImmersion.lift_fac _ _ _
  refine ⟨⟨L, ?_, e', ?_⟩, hL⟩
  · intro i
    apply (cancel_mono j).mp
    rw [Category.assoc, ← hc, ← Category.assoc, hL, hL, Category.assoc, Nat.mul_succ, T.advance]
  · intro y i
    exact j.isOpenEmbedding.injective ((he' y i).trans (congrArg (fun a ↦ a.base y) (hL i)).symm)

end PathCone

end ScottishTwentyFive.Eventual.Rigid
end
