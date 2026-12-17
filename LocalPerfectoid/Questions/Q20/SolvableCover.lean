module
public import LocalPerfectoid.Questions.Q20.Solvable

/-! # Solvable splitting covers for individual elements -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Finset

open Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {A B D : Type}
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [CommRing D] [Algebra A D]

/-- An equivariant perfectoid target for a possibly nonreduced algebra. -/
def HasTarget (p : ℕ) [Fact p.Prime] (G : Type) [Group G]
    (A B : Type) [CommRing A] [UniformSpace A] [CommRing B] [Algebra A B] : Prop :=
  ∃ (P : Type) (_ : CommRing P) (_ : UniformSpace P) (_ : IsUniformAddGroup P)
    (_ : IsTopologicalRing P) (_ : IsTateRing P) (_ : CompleteSpace P) (_ : T2Space P)
    (_ : IsPerfectoidTateRing p P) (_ : Algebra A P) (_ : MulSemiringAction G P)
    (_ : ContinuousConstSMul G P) (_ : SMulCommClass G A P) (_ : Algebra.IsInvariant A P G),
    IsEmbedding (algebraMap A P) ∧ Nonempty (B →ₐ[A] P)

omit [Algebra.IsIntegral A B] in
private theorem of_reduced (G : Type) [Group G] [Fintype G] [Group.IsSolvable G]
    [MulSemiringAction G D] [SMulCommClass G A D] [Algebra.IsInvariant A D G] [IsReduced D]
    (hu : IsUnit (Nat.card G : A)) (hi : Injective (algebraMap A D)) (j : B →ₐ[A] D) :
    HasTarget p G A B := by
  classical
  let H : Subgroup G := ⊤
  have : Algebra.IsInvariant A D H := ⟨fun x hx ↦ Algebra.IsInvariant.isInvariant
    (A := A) (G := G) x (fun g ↦ hx ⟨g, Subgroup.mem_top _⟩)⟩
  have := Algebra.IsInvariant.isIntegral A D G
  obtain ⟨E, _, _, _, hc, hInv, i, hj, hE, he⟩ := enlarge (A := A) H
    (Laurent.perfectoid_swan (p := p)) hi
      (by rw [← Nat.card_eq_fintype_card]; exact unit_subgroup H hu)
  have : SMulCommClass G A E := comm_of_fix (fun g a ↦ by
    rw [← i.commutes]
    exact (he g _).trans (congrArg i (smul_algebraMap g a)))
  have : Algebra.IsInvariant A E G := ⟨fun x hx ↦ hInv.isInvariant x (fun g ↦ hx g.val)⟩
  have := Algebra.IsInvariant.isIntegral A E G
  have hi' : Injective (algebraMap A E) :=
    fun a b h ↦ hi (hj (by rw [i.commutes, i.commutes, h]))
  obtain ⟨w, hw⟩ := exists_parameter A
  obtain ⟨P, _, _, _, _, _, _, _, ht, _, act, hc, hcomm, hInv, he, ⟨ρ⟩⟩ :=
    cover_order G hu hi' hw (perfectoid_order (p := p) G hu hi' hE w hw)
  exact ⟨P, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ht, _, act, hc, hcomm, hInv, he, ⟨ρ.comp (i.comp j)⟩⟩

/-- No Swan condition on the source. The target receives an algebra map,
with injectivity required only on the base. -/
theorem target_order (G : Type) [Group G] [Fintype G] [Group.IsSolvable G]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    (hu : IsUnit (Nat.card G : A)) (hi : Injective (algebraMap A B)) :
    HasTarget p G A B := by
  obtain ⟨w, hw⟩ := exists_parameter A
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  let := localize B w hw
  let : UniformSpace B := awayUniformSpace (parameter B w) B
  let : IsUniformAddGroup B := isUniformAddGroup_awayUniformSpace (π := parameter B w)
  let : IsTopologicalRing B := isTopologicalRing_awayTopology (π := parameter B w)
  have hb := hasBasis_nhds_zero_awayTopology (π := parameter B w) (A := B)
  let : IsTateRing B := isTateRing_of_hasBasis hb
  have : IsUniform B := uniform hb
  have : IsReduced (Completion B) := IsUniform.isReduced
  obtain ⟨a, act, hc, hcomm, hInv, he, hej, _⟩ := completed (G := G) hw hb hi
    (by rwa [← Nat.card_eq_fintype_card])
  let f : B →ₐ[A] Completion B :=
    { Completion.coeRingHom with commutes' := fun a ↦ (hej a).symm }
  exact of_reduced G hu he.injective f

theorem target (G : Type) [Group G] [Fintype G] [Group.IsSolvable G]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    (hu : IsUnit (p : A)) (hi : Injective (algebraMap A B)) :
    HasTarget p G A B := by
  exact target_order G (unit_nat hu Nat.card_pos) hi

/-- An individual equation splits over a finite solvable invariant algebra.
All auxiliary objects may depend on the element. -/
def Split {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (b : B) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : Group.IsSolvable G)
    (R : Type) (_ : CommRing R) (_ : Algebra A R) (_ : MulSemiringAction G R)
    (_ : SMulCommClass G A R) (_ : Algebra.IsInvariant A R G)
    (n : ℕ) (x : Fin n → R) (F : A[X]),
    Injective (algebraMap A R) ∧ aeval b F = 0 ∧
      F.map (algebraMap A R) = ∏ i, (X - C (x i))

/-- The target extension need not carry an action and need not be faithful. -/
theorem of_splitting (hu : IsUnit (p : A)) (hs : SwanSeminormal B)
    (h : ∀ b : plus A B, Split (A := A) b.val)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw := by
  obtain ⟨v⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  apply Descent.perfectoid_of_scaled v _ w hw
  intro b
  obtain ⟨G, _, _, _, R, _, _, _, _, _, n, x, F, hi, hb, hx⟩ := h b
  have := Algebra.IsInvariant.isIntegral A R G
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, _, _, _, he, ⟨ρ⟩⟩ := target G hu hi
  apply Descent.scaled_of_splitting G he v b hs (fun i ↦ ρ (x i)) F hb
  have ht := congrArg (Polynomial.map ρ.toRingHom) hx
  rw [Polynomial.map_map, show ρ.toRingHom.comp (algebraMap A R) = algebraMap A P from
    RingHom.ext ρ.commutes] at ht
  simpa only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using ht

end ScottishTwenty.Solvable
end
