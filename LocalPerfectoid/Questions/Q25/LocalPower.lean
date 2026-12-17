module
public import LocalPerfectoid.Questions.Q25.LocalPull
public import LocalPerfectoid.Questions.Q25.PathPowers

/-! # Locally dense perfectoid charts give all pathwise fractional power approximations -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Local

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function

open CategoryTheory Topology TopologicalSpace UniformSpace
open TauCeti.Huber.PairOfDefinition
open ScottishTwentyOne.Tilde

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [IsTateRing A]
    {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsTateRing B]
    (S : Pair B) (hs : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (P : PairOfDefinition A)

variable {p : ℕ} [hp : Fact p.Prime]

theorem chart_root [IsPerfectoidTateRing p B] (y : spa S.plus)
    (a : powerBoundedSubring B) (m : ℕ) : ∃ b : B, y.val.valuation (a.val - b ^ (p ^ m)) < 1 := by
  have h : ∀ n : ℕ, ∃ b : powerBoundedSubring B, (p : powerBoundedSubring B) ∣ a - b ^ (p ^ n) := by
    intro n
    induction n with
    | zero => exact ⟨a, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨b, hb⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) c
      refine ⟨b, ?_⟩
      rw [pow_succ', pow_mul]
      exact (show a - (b ^ p) ^ (p ^ n) = (a - c ^ (p ^ n)) + (c ^ (p ^ n) - (b ^ p) ^ (p ^ n)) by
        ring).symm ▸
        dvd_add hc (hb.trans (sub_dvd_pow_sub_pow _ _ _))
  obtain ⟨b, c, hc⟩ := h m
  refine ⟨b, ?_⟩
  have he := congrArg (powerBoundedSubring B).subtype hc
  simp only [map_sub, map_pow, map_mul, map_natCast, Subring.coe_subtype] at he
  rw [he, mul_comm]
  exact ((isContinuous_def _).mp
    ((mem_spa_iff _ _).mp y.property).1).lt_one_of_isTopologicallyNilpotent
    ((mem_powerBoundedSubring.mp c.property).isTopologicallyNilpotent_mul
      (IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p))

theorem LocallyDense.path_powers {f : A →+* A} (H : LocallyDense f p) : PathPowers f p := by
  intro x a m
  obtain ⟨R, _, _, _, _, _, _, _, S, hs, Q, hQ, P, ι, hc, hplus, y, hB, ht, hx, hd⟩ := H x
  let r : powerBoundedSubring R := ⟨ι 0 a,
    S.isRingOfIntegralElements.le_powerBoundedSubring (hplus 0 _ a.property)⟩
  obtain ⟨z, hz⟩ := chart_root (p := p) S y r m
  have hy := ((mem_spa_iff _ _).mp y.property).1
  obtain ⟨b, hb, n, V, h, hb'⟩ := hd.inter_open_nonempty _
    (strict_open y.val hy (RingHom.id R) continuous_id (ι 0 a) (p ^ m)) ⟨z, hz⟩
  have he : ι n ((f ^ n) a) = ι 0 a := by
    clear hb' h
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ']; exact (ht n _).trans ih
  refine ⟨n, ?_⟩
  rw [hx n]
  exact replace_section S hs Q hQ (P n) (ι n) (hc n) (hplus n) h y ((f ^ n) a) b (p ^ m) hb'
    (by rw [he]; exact hb)

end ScottishTwentyFive.Eventual.Local
end
