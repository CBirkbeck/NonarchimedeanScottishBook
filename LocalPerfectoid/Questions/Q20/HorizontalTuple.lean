module

public import LocalPerfectoid.Questions.Q20.CollisionMultiples
public import LocalPerfectoid.Questions.Q20.OrbitTorsion
public import LocalPerfectoid.Questions.Q20.TupleAction

/-! # Equivariant collision tuples above a horizontal prime -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Descent

variable {A P Λ : Type} (G : Type) [CommRing A] [CommRing P] [Algebra A P]
    [Group G] [Fintype G] [MulSemiringAction G P] [SMulCommClass G A P] [MulAction G Λ]
    {t : Λ → P} (ht : ∀ (g : G) i, g • t i = t (g • i))

private def orbitSum (z : Λ → P) := ∑ g : G, turn g z

variable (A) in
include ht in
private theorem sum_mem_tuple {z : Λ → P} (hz : z ∈ collision t) :
    orbitSum G z ∈ tuples A G t := by
  refine tuple_of_fixed A ((collision t).sum_mem (fun g _ ↦ turn_mem ht g hz)) ?_
  intro g
  funext i
  unfold orbitSum turn
  rw [Finset.sum_apply, Finset.sum_apply, Finset.smul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h ↦ by
    simp [mul_smul]

include ht in
private theorem trace_mem (q : Ideal A) (z : Λ → P)
    (hz : z ∈ q • ((collision t).toSubmodule.restrictScalars A)) :
    ∃ w ∈ q.map (algebraMap A (tuples A G t)), w.val = orbitSum G z := by
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro a ha b hb
    let u : tuples A G t := ⟨orbitSum G b, sum_mem_tuple A G ht hb⟩
    refine ⟨algebraMap A (tuples A G t) a * u,
      Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha), ?_⟩
    change algebraMap A (Λ → P) a * orbitSum G b = orbitSum G (a • b)
    rw [← Algebra.smul_def]
    unfold orbitSum
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun g _ ↦ funext fun i ↦ (smul_comm g a (b (g⁻¹ • i))).symm
  · rintro a b ⟨u, hu, he⟩ ⟨v, hv, hf⟩
    refine ⟨u + v, Ideal.add_mem _ hu hv, ?_⟩
    change u.val + v.val = _
    rw [he, hf]
    unfold orbitSum
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ ↦ funext fun i ↦
      (smul_add g (a (g⁻¹ • i)) (b (g⁻¹ • i))).symm

/-- Multiplying by a positive integer suffices for algebraic descent
into the extended prime. Over a characteristic-zero point that integer
becomes invertible. Neither the order nor p is inverted here. -/
theorem horizontal_tuple [Fintype Λ] [Algebra.IsInvariant A P G]
    (hP : ∀ J : Ideal P, J.IsRadical → J * J = J)
    (hS : ∀ J : Ideal P, J.IsRadical → SwanSeminormal (P ⧸ J))
    (hi : Function.Injective (algebraMap A P)) (q : Ideal A) [q.IsPrime]
    (t : Λ → P) (ht : ∀ (g : G) i, g • t i = t (g • i))
    (hm : ∀ i, t i ∈ (q.map (algebraMap A P)).radical) :
    ∃ n : ℕ, 0 < n ∧ (n : tuples A G t) * rootsTuple A G t ht ∈
      q.map (algebraMap A (tuples A G t)) := by
  obtain ⟨n, hn, hn'⟩ := collision_multiple t hP hS _ (orbit_torsion G hi q hP) hm
  have hx : (n : P) • t ∈ q • ((collision t).toSubmodule.restrictScalars A) := by
    rw [← Ideal.smul_restrictScalars]
    exact hn'
  obtain ⟨w, hw, he⟩ := trace_mem G ht q _ hx
  refine ⟨Fintype.card G * n, Nat.mul_pos Fintype.card_pos hn, ?_⟩
  have hg (g : G) : turn g ((n : P) • t) = (n : P) • t := by
    funext i
    have hgn : g • (n : P) = n := map_natCast (MulSemiringAction.toRingHom G P g) n
    simp [turn, smul_mul', ht, hgn]
  have ee : w = (↑(Fintype.card G * n) : tuples A G t) * rootsTuple A G t ht := by
    apply Subtype.ext
    rw [he]
    unfold orbitSum
    simp only [hg, Finset.sum_const, Finset.card_univ]
    funext i
    change (Fintype.card G • ((n : P) • t)) i =
      ((Fintype.card G * n : ℕ) : Λ → P) i * t i
    simp [nsmul_eq_mul, mul_assoc]
  exact ee ▸ hw

end ScottishTwenty.Ordinary
end
