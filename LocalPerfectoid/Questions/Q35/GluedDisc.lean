module

public import LocalPerfectoid.Questions.Q35.GluedDiscWitness

/-!
# Failure of a uniform bound for the pairs of glued discs

The explicit elements zᵢ become power-bounded in the completed rational
chart of any continuous image. Their evaluation gaps at zero rule out a
single bound across all pairs of discs.
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook.Obstruction.GluedDisc.Data
open TauCeti.Huber TauCeti.Localization

variable {K : Type} [NontriviallyNormedField K] (d : Data K)
  {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]

theorem z_powerBounded (f : d.A →+* B) (hf : Continuous f) (P : PairOfDefinition B)
    (i : ℕ) :
    IsPowerBounded ((shrink (Units.map f.toMonoidHom d.u) (f d.w)).ι P (f (d.z i))) := by
  let v := Units.map f.toMonoidHom d.u
  let c := shrink v (f d.w)
  let g := (c.ι P).comp f
  have hg : Continuous g := (c.continuous_ι P).comp hf
  have hL (a : d.A) (ha : a ∈ d.L) : IsPowerBounded (g a) :=
    ((d.mem_L_iff _).mp ha).map_of_isTateRing hg.continuousAt
  have hw : IsPowerBounded (g (d.w * ↑d.u⁻¹)) := by
    rw [RingHom.comp_apply, map_mul]
    exact fraction_powerBounded P v (f d.w)
  change IsPowerBounded (g (d.z i))
  apply IsPowerBounded.of_pow (n := 2) (by decide)
  rw [← map_pow, z_sq, map_mul, map_prod]
  apply (hL _ (d.x_integral i)).mul
  rw [← mem_powerBoundedSubring]
  apply Subring.prod_mem
  intro a _
  rw [map_sub]
  exact Subring.sub_mem _ (mem_powerBoundedSubring.mpr hw)
    (mem_powerBoundedSubring.mpr (hL _ (d.t_integral a)))

theorem failure (f : d.A →+* B) (hf : Continuous f) (P : PairOfDefinition B) :
    ¬ ∃ N : ℕ, ∀ (b : Branch d.u d.w d.π) (z : d.A),
      IsPowerBounded ((shrink (Units.map f.toMonoidHom d.u) (f d.w)).ι P (f z)) →
        ‖d.π‖ ^ N * ‖(b.left z).eval 0 - (b.right z).eval 0‖ ≤ ‖d.π‖ ^ b.S.card := by
  rintro ⟨N,hN⟩
  exact (d.eval_gap N).not_ge (hN (d.branch N) (d.z N) (d.z_powerBounded f hf P N))

end LocalPerfectoid.ScottishBook.Obstruction.GluedDisc.Data
