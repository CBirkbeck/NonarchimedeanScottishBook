module
public import LocalPerfectoid.Questions.Q20.ContentApprox
public import LocalPerfectoid.Questions.Q20.OrderSeries
public import LocalPerfectoid.Questions.Q20.ClosedGraph

/-! # A common integral bound on the order tests for a Tate-linear functional -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n t : ℕ} {v : B}

local notation "j" => algebraMap A B

/-- A margin of three units in the denominator absorbs the loss from
passing to a convergent sum. -/
lemma divide_sum (hs : SwanSeminormal B) (hn : 0 < n) {d x : A}
    (hv : j d ∣ v ^ n) (l : B →ₗ[A] A) (ht : 3 * n ≤ t + 3)
    (hx : OrderCut d t (t + 3) x) : d ∣ x * l v := by
  have : IsReduced B := reduced_of_swan hs
  obtain ⟨m, hm, hx⟩ := hx
  let k := (t + 3) * m
  have hk : 0 < k := by unfold k; positivity
  have he : k * n + 1 ≤ (t * m + 1) * n + k := by
    unfold k
    nlinarith [Nat.mul_le_mul_right m ht]
  have hd : j d ^ (k * n + 1) ∣ (j x * v) ^ (k * n) := by
    apply (pow_dvd_pow _ he).trans
    rw [pow_add, mul_pow]
    apply mul_dvd_mul
    · rw [pow_mul, pow_mul (j x) _ n, ← map_pow j d, ← map_pow j x]
      exact pow_dvd_pow_of_dvd (map_dvd j hx) n
    · rw [mul_comm _ n, pow_mul v]
      exact pow_dvd_pow_of_dvd hv _
  obtain ⟨a, ha⟩ := hd
  obtain ⟨w, hw, _⟩ := hs.divide (Nat.mul_pos hk hn) ha
  exact scalar_multiple l ⟨w, hw.symm⟩

variable [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

local notation "O" => powerBoundedSubring A

include hp in
/-- After scaling by one unit the scalar satisfies all the integral
divisibilities simultaneously, with no continuity assumption on l. -/
lemma tate_bound (hs : SwanSeminormal B) (hn : 0 < n) {d : O}
    (hv : j d.val ∣ v ^ n) (l : B →ₗ[A] A) (ht : 3 * n ≤ t + 3) :
    ∃ z : O, (∃ u : A, IsUnit u ∧ z.val = u * l v) ∧ DividesAt d z (t + 2) := by
  let I := {x : O // OrderCut d (t + 1) (t + 3) x}
  let y : I → O := fun i ↦ i.val
  have H : ∀ c : I → A, Tendsto c cofinite (𝓝 0) →
      ∃ b : A, d.val * b = l v * ∑' i, c i * (y i).val := by
    intro c hc
    have hx := order_series (p := p) d (Nat.succ_pos _) y (fun i ↦ i.property) c hc
    obtain ⟨b, hb⟩ := divide_sum hs hn hv l ht hx
    exact ⟨b, by rw [← hb, mul_comm]⟩
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  obtain ⟨w, hw, _, _⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (R := A) (p := p)
  obtain ⟨N, hN⟩ := bound d.val (l v) y H hw
  obtain ⟨k, hk⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent
    hw.isTopologicallyNilpotent
    ((isOpen_powerBoundedSubring A).mem_nhds (powerBoundedSubring A).zero_mem) (w.val ^ N * l v)
  refine ⟨⟨_, hk⟩, ⟨w.val ^ N * w.val ^ k, (hw.isUnit.pow _).mul (hw.isUnit.pow _), ?_⟩, ?_⟩
  · change w.val ^ N * l v * w.val ^ k = _
    ring
  intro M x a hM hx ha
  have hx' : OrderCut d (t + 2) (t + 3) x := by
    obtain ⟨m, hm, hx⟩ := hx
    exact ⟨M * m, Nat.mul_pos hM hm, by rw [← mul_assoc, ← mul_assoc]; exact hx⟩
  have ha' : OrderCut d (t + 1) (t + 3) a :=
    hx'.lower (by omega) ha (by omega)
  obtain ⟨b, hb⟩ := hN ⟨a, ha'⟩
  refine ⟨b * w ^ k, Subtype.ext ?_⟩
  change d.val * b.val = w.val ^ N * l v * a.val at hb
  change a.val * (w.val ^ N * l v * w.val ^ k) = d.val * (b.val * w.val ^ k)
  rw [← mul_assoc d.val, hb]
  ring

end ScottishTwenty.Content
end
