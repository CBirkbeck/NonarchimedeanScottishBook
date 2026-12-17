module

public import LocalPerfectoid.Questions.Q20.DenseSquare
public import LocalPerfectoid.Questions.Q20.Applications

/-!
# Closures of products and powers of ideals in perfectoid Tate rings

For ideals with radical closures, the product is dense in the intersection
of the closures. The corresponding equality for a positive power and the
closure of the radical of the original ideal holds exactly when the
original ideal has radical closure.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary.Double

open TauCeti.Huber TauCeti.Perfectoid

section Topology

variable {P : Type*} [CommRing P] [TopologicalSpace P] [IsTopologicalRing P]

/-- The product of the closures lies in the closure of the product. -/
theorem closure_mul_le (I J : Ideal P) :
    I.closure * J.closure ≤ (I * J).closure := by
  refine Ideal.mul_le.mpr fun x hx y hy ↦ ?_
  have hm : (x, y) ∈ closure ((I : Set P) ×ˢ (J : Set P)) := by
    rw [closure_prod_eq]
    exact ⟨hx, hy⟩
  exact map_mem_closure (f := fun z : P × P ↦ z.1 * z.2) continuous_mul hm
    (show Set.MapsTo (fun z : P × P ↦ z.1 * z.2) ((I : Set P) ×ˢ (J : Set P))
      ((I * J : Ideal P) : Set P) from fun _ h ↦ Ideal.mul_mem_mul h.1 h.2)

private theorem closure_le {I J : Ideal P} (h : I ≤ J) : I.closure ≤ J.closure :=
  closure_mono (show (I : Set P) ⊆ (J : Set P) from h)

/-- A radical closure already contains the closure of the radical. -/
theorem radical_closure_of_isRadical {J : Ideal P} (h : J.closure.IsRadical) :
    J.radical.closure = J.closure := by
  have hle := h.radical_le_iff.mpr
    (show J ≤ J.closure from fun _ hx ↦ subset_closure hx)
  refine le_antisymm ?_ (closure_le Ideal.le_radical)
  exact closure_minimal (show (J.radical : Set P) ⊆ closure (J : Set P) from hle)
    isClosed_closure

end Topology

variable {P : Type} [CommRing P] [UniformSpace P] [IsUniformAddGroup P]
    [IsTopologicalRing P] [IsTateRing P] [CompleteSpace P] [T2Space P]
    (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p P]

include p

/-- The closure of a radical ideal of a perfectoid Tate ring is radical. -/
theorem radical_closure (J : Ideal P) (hr : J.IsRadical) : J.closure.IsRadical := by
  have h := (perfectoid_lattice p P).closed J
  rw [hr.radical] at h
  exact h.2

/-- The product of two ideals having radical closures is dense in the
intersection of the closures. -/
theorem closure_mul (I J : Ideal P) (hi : I.closure.IsRadical) (hj : J.closure.IsRadical) :
    (I * J).closure = I.closure ⊓ J.closure := by
  refine le_antisymm (le_inf (closure_le Ideal.mul_le_left) (closure_le Ideal.mul_le_right)) ?_
  let K := I.closure ⊓ J.closure
  have hc : IsClosed (K : Set P) :=
    (show IsClosed (closure (I : Set P)) from isClosed_closure).inter isClosed_closure
  have hr : K.IsRadical := hi.inf hj
  have hle : K ^ 2 ≤ (I * J).closure := by
    rw [pow_two]
    exact (Ideal.mul_mono (show K ≤ I.closure from inf_le_left)
      (show K ≤ J.closure from inf_le_right)).trans (closure_mul_le I J)
  intro x hx
  exact closure_minimal (show (↑(K ^ 2) : Set P) ⊆ closure (↑(I * J) : Set P) from hle)
    isClosed_closure (dense_square p K hc hr x hx)

/-- Powers of an ideal with radical closure have the same closure. -/
theorem closure_power_of_isRadical (J : Ideal P) (hr : J.closure.IsRadical)
    {n : ℕ} (hn : 0 < n) : (J ^ n).closure = J.closure := by
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one]
  | succ n _ ih =>
    rw [pow_succ, closure_mul p _ _ (ih.symm ▸ hr) hr, ih, inf_idem]

/-- The closure of a positive ideal power equals the closure of the
radical precisely when the original ideal has radical closure. -/
theorem closure_power_iff (J : Ideal P) {n : ℕ} (hn : 0 < n) :
    (J ^ n).closure = J.radical.closure ↔ J.closure.IsRadical := by
  constructor
  · intro he
    have h : J.closure = J.radical.closure :=
      le_antisymm (closure_le Ideal.le_radical)
        (he ▸ closure_le (Ideal.pow_le_self hn.ne'))
    rw [h]
    exact ((perfectoid_lattice p P).closed J).2
  · intro hr
    rw [closure_power_of_isRadical p J hr hn, radical_closure_of_isRadical hr]

/-- Radicality of the closure of one positive power is equivalent to
radicality of the closure of the ideal. -/
theorem radical_closure_power_iff (J : Ideal P) {n : ℕ} (hn : 0 < n) :
    (J ^ n).closure.IsRadical ↔ J.closure.IsRadical := by
  constructor
  · intro hr
    have hle : J ≤ (J ^ n).closure :=
      fun _ hx ↦ hr ⟨n, subset_closure (show _ ∈ (↑(J ^ n) : Set P) from Ideal.pow_mem_pow hx n)⟩
    have he : J.closure = (J ^ n).closure :=
      le_antisymm (closure_minimal
        (show (J : Set P) ⊆ closure (↑(J ^ n) : Set P) from hle) isClosed_closure)
        (closure_le (Ideal.pow_le_self hn.ne'))
    rwa [he]
  · intro hr
    rwa [closure_power_of_isRadical p J hr hn]

/-- Every radical ideal contains its powers densely, even before closure. -/
theorem dense_power_of_radical (J : Ideal P) (hr : J.IsRadical)
    (n : ℕ) (x : P) (hx : x ∈ J) : x ∈ closure (↑(J ^ n) : Set P) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact subset_closure (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
  change x ∈ (J ^ n).closure
  rw [closure_power_of_isRadical p J (radical_closure p J hr) hn]
  exact subset_closure hx

/-- Finite products of ideals with radical closures are dense in the
corresponding finite intersections, with repetitions allowed. -/
theorem closure_prod {ι : Type*} (s : Finset ι) (I : ι → Ideal P)
    (hr : ∀ i ∈ s, (I i).closure.IsRadical) :
    (∏ i ∈ s, I i).closure = s.inf (fun i ↦ (I i).closure) := by
  classical
  suffices h : (∏ i ∈ s, I i).closure = s.inf (fun i ↦ (I i).closure) ∧
      (∏ i ∈ s, I i).closure.IsRadical from h.1
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.inf_empty, Ideal.one_eq_top,
      Ideal.closure_eq_of_isClosed _ (by simp)]
    exact ⟨rfl, fun _ _ ↦ Submodule.mem_top⟩
  | @insert i s hnot ih =>
    obtain ⟨he, h⟩ := ih (fun j hj ↦ hr j (Finset.mem_insert_of_mem hj))
    have hri := hr i (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert hnot, Finset.inf_insert, closure_mul p _ _ hri h]
    exact ⟨congrArg ((I i).closure ⊓ ·) he, hri.inf h⟩

end ScottishTwenty.Ordinary.Double

end
