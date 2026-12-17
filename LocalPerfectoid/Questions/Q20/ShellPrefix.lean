module
public import LocalPerfectoid.Questions.Q20.ShellSplitting

/-! # Gluing finite prefixes to a vanishing tail -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Filter Topology IsUltrametricDist

variable {A Z : Type} [NormedCommRing A] [NormedCommRing Z]
    {E F : ℕ → Type} [∀ i, NormedCommRing (E i)] [∀ i, NormedCommRing (F i)]
    {U V : ℕ → Type} [∀ i, NormedCommRing (U i)] [∀ i, NormedCommRing (V i)]

/-- Finite Laurent gluing. The union at stage i contains shells 0 through i.
The maps L and R restrict adjacent shells to their common boundary. -/
structure PrefixMaps (U : ℕ → Type) [∀ i, NormedCommRing (U i)]
    (L : ∀ i, E i →+* F i) (R : ∀ i, E (i + 1) →+* F i) where
  part : ∀ i j, j ≤ i → U i →+* E j
  start : Function.Surjective (part 0 0 le_rfl)
  step : ∀ i (u : U i) (x : E (i + 1)), L i (part i i le_rfl u) = R i x →
    ∃ v : U (i + 1), (∀ j (h : j ≤ i), part (i + 1) j (Nat.le_succ_of_le h) v = part i j h u) ∧
      part (i + 1) (i + 1) le_rfl v = x

variable {L : ∀ i, E i →+* F i} {R : ∀ i, E (i + 1) →+* F i}

/-- No boundedness hypothesis is required to glue a finite prefix. -/
theorem PrefixMaps.matching (D : PrefixMaps U L R) (x : ∀ i, E i)
    (hx : ∀ i, L i (x i) = R i (x (i + 1))) (i : ℕ) :
    ∃ u : U i, ∀ j (h : j ≤ i), D.part i j h u = x j := by
  induction i with
  | zero =>
    obtain ⟨u, hu⟩ := D.start (x 0)
    refine ⟨u, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    exact hu
  | succ i ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv, he⟩ := D.step i u (x (i + 1)) (by rw [hu, hx])
    refine ⟨v, fun j hj ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact he
    · exact (hv _ (Nat.le_of_lt_succ hj)).trans (hu _ _)

/-- The two sides of the full Laurent cut at i have rings U i and V i.
The inner side contains every later shell and the closed fibre Z.
Only the additive difference map needs a uniform estimate. -/
structure BaseCuts (U V : ℕ → Type) [∀ i, NormedCommRing (U i)] [∀ i, NormedCommRing (V i)]
    (a : ∀ i, A →+* E i) (z : A →+* Z)
    (L : ∀ i, E i →+* F i) (R : ∀ i, E (i + 1) →+* F i) (M : ℝ)
    extends PrefixMaps U L R where
  tail : ∀ i j, i < j → V i →+* E j
  boundary : ∀ i, V i →+* Z
  edge : ∀ i, V i →+* F i
  part_le : ∀ i j h u, ‖part i j h u‖ ≤ ‖u‖
  tail_le : ∀ i j h v, ‖tail i j h v‖ ≤ ‖v‖
  boundary_le : ∀ i v, ‖boundary i v‖ ≤ ‖v‖
  edge_le : ∀ i x, ‖L i x‖ ≤ ‖x‖
  join : ∀ i (u : U i) (v : V i), L i (part i i le_rfl u) = edge i v →
    ∃ b : A, (∀ j (h : j ≤ i), a j b = part i j h u) ∧
      (∀ j (h : i < j), a j b = tail i j h v) ∧ z b = boundary i v
  split : ∀ i (w : F i), ∃ (u : U i) (v : V i),
    L i (part i i le_rfl u) - edge i v = w ∧ ‖u‖ ≤ M * ‖w‖ ∧ ‖v‖ ≤ M * ‖w‖

variable {a : ∀ i, A →+* E i} {z : A →+* Z} {M : ℝ}

namespace BaseCuts

/-- Estimate on both sides of a single cut, relative to a matching family
outside and zero inside. -/
theorem truncate (D : BaseCuts U V a z L R M) (hm : 0 ≤ M)
    (x : ∀ i, E i) (hx : ∀ i, L i (x i) = R i (x (i + 1))) (i : ℕ) :
    ∃ b : A, (∀ j, j ≤ i → ‖a j b - x j‖ ≤ M * ‖x i‖) ∧
      (∀ j, i < j → ‖a j b‖ ≤ M * ‖x i‖) ∧ ‖z b‖ ≤ M * ‖x i‖ := by
  obtain ⟨u, hu⟩ := D.matching x hx i
  obtain ⟨r, s, he, hr, hs⟩ := D.split i (L i (x i))
  have h := mul_le_mul_of_nonneg_left (D.edge_le i (x i)) hm
  obtain ⟨b, hb, hb', hz⟩ := D.join i (u - r) (-s) (by
    rw [map_sub, map_sub, map_neg, hu, ← he, sub_right_comm, sub_self, zero_sub])
  refine ⟨b, ?_, ?_, ?_⟩
  · intro j hj
    rw [hb j hj, map_sub, hu, sub_right_comm, sub_self, zero_sub, norm_neg]
    exact (D.part_le _ _ _ _).trans (hr.trans h)
  · intro j hj
    rw [hb' j hj, map_neg, norm_neg]
    exact (D.tail_le _ _ _ _).trans (hs.trans h)
  · rw [hz, map_neg, norm_neg]
    exact (D.boundary_le _ _).trans (hs.trans h)

variable [∀ i, IsUltrametricDist (E i)]

/-- An arbitrarily accurate global approximation, uniform in the shell index. -/
theorem approximate (D : BaseCuts U V a z L R M) (hm : 0 ≤ M)
    (x : ∀ i, E i) (hx : ∀ i, L i (x i) = R i (x (i + 1)))
    (ht : Tendsto (fun i ↦ ‖x i‖) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : A, ‖z b‖ ≤ ε ∧ ∀ i, ‖a i b - x i‖ ≤ ε := by
  have hm' : Tendsto (fun i ↦ M * ‖x i‖) atTop (𝓝 0) := by simpa using ht.const_mul M
  obtain ⟨i, hi⟩ := eventually_atTop.1
    ((hm'.eventually (gt_mem_nhds hε)).and (ht.eventually (gt_mem_nhds hε)))
  have h : M * ‖x i‖ ≤ ε := (hi i le_rfl).1.le
  obtain ⟨b, hb, hb', hz⟩ := D.truncate hm x hx i
  refine ⟨b, hz.trans h, fun j ↦ ?_⟩
  rcases le_or_gt j i with hj | hj
  · exact (hb j hj).trans h
  rw [sub_eq_add_neg]
  apply (norm_add_le_max _ _).trans
  rw [norm_neg]
  exact max_le ((hb' j hj).trans h) (hi j hj.le).2.le

end BaseCuts
end ScottishTwenty.Shell
end
