module
public import LocalPerfectoid.Questions.Q20.ProductDescent
public import LocalPerfectoid.Questions.Q20.CycloCover
public import LocalPerfectoid.Questions.Q20.AffineAction
public import LocalPerfectoid.Questions.Q20.CyclicGroup

/-! # Prime order actions, without restriction on the residue characteristic -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Vertical

open Polynomial Function MulSemiringAction

variable {A B E : Type} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing E] [Algebra A E]

open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology

variable {p : ℕ} [hp : Fact p.Prime]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A))

variable (G : Type) [Group G] [Finite G]

omit [Finite G] in
/-- Cyclic groups of order p over a base with a cyclotomic parameter. -/
theorem cyclotomic_case (hG : Nat.card G = p) (ξ : powerBoundedSubring A)
    (hξ : ξ ^ p = 1) (hperiod : Associated ((1 - ξ) ^ (p - 1)) (p : powerBoundedSubring A))
    (hgeom : ∑ n ∈ Finset.range p, ξ ^ n = 0) : Ordered.groupCase p w hw G := by
  have : IsCyclic G := isCyclic_of_prime_card hG
  obtain ⟨g, hgen⟩ := IsCyclic.exists_generator (α := G)
  have hg : g ^ p = 1 := by rw [← hG]; exact pow_card_eq_one'
  intro B _ _ _ _ _ _ hi hs
  let u := MulSemiringAction.toAlgHom A B g
  have hfix : ∀ b : B, u b = b → ∃ a, b = algebraMap A B a := by
    intro b hb
    have ht : Subgroup.zpowers g ≤ MulAction.stabilizer G b :=
      Subgroup.zpowers_le.mpr hb
    obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G) b (fun x ↦ ht (hgen x))
    exact ⟨a, ha.symm⟩
  have hpow : ∀ b : B, u^[p] b = b := by
    intro b
    change (fun x ↦ g • x)^[p] b = b
    simp only [smul_iterate, hg, one_smul]
  exact perfectoid_cyclic ξ hξ hperiod hgeom hs hi u hfix hpow w hw

/-- A wild prime order action gives perfectoid completion, without
assuming regularity of p, a cyclotomic base or a finite module. -/
theorem prime_case (hG : Nat.card G = p) : Ordered.groupCase p w hw G := by
  let := Fintype.ofFinite G
  cases subsingleton_or_nontrivial A with
  | inl hA =>
    exact cyclotomic_case w hw G hG 1 (one_pow _)
      ⟨1, Subsingleton.elim _ _⟩ (Subsingleton.elim _ _)
  | inr hA =>
    obtain ⟨E, _, _, _, _, _, _, _, _, _, _, _, _, _, hk, ξ, hξ, ht, hg⟩ :=
      Cyclotomic.cover p (A := A)
    obtain ⟨v, hv⟩ := exists_parameter E
    exact change_base w hw G (ZMod p)ˣ hk v hv (cyclotomic_case v hv G hG ξ hξ ht hg)

theorem prime_or_one (hG : (Nat.card G).Prime ∨ Nat.card G = 1) :
    Ordered.groupCase p w hw G := by
  by_cases ht : p ∣ Nat.card G
  · exact prime_case w hw G (((hG.resolve_right
      (by intro h; exact hp.out.not_dvd_one (h ▸ ht))).eq_one_or_self_of_dvd p ht).resolve_left
        hp.out.ne_one).symm
  have : IsIntegralPerfectoid p (powerBoundedSubring A) :=
    (isRingOfIntegralElements_powerBoundedSubring A).isIntegralPerfectoid
  have hu : IsUnit (Nat.card G : A) := by
    rw [← map_natCast (algebraMap (powerBoundedSubring A) A)]
    exact (Tame.unit_order (S := powerBoundedSubring A) Nat.card_pos
      (hp.out.coprime_iff_not_dvd.mpr ht).symm).map _
  intro B _ _ _ _ _ _ hi hs
  have hc : IsCyclic G := by
    rcases hG with hG | hG
    · have : Fact (Nat.card G).Prime := ⟨hG⟩
      exact isCyclic_of_prime_card (p := Nat.card G) rfl
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hG).1
      infer_instance
  obtain ⟨g, hgen⟩ := IsCyclic.exists_generator (α := G)
  exact Solvable.generated hG rfl g pow_card_eq_one' hgen hu hi hs w hw

theorem perfectoid [Algebra.IsIntegral A B]
    (hs : SwanSeminormal B) (hi : Injective (algebraMap A B))
    (f : B →ₐ[A] B) (hfix : ∀ b : B, f b = b → ∃ a, b = algebraMap A B a)
    (h : ∀ z, f^[p] z = z) : PerfectoidCompletion B w p hw := by
  let : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  obtain ⟨act, _, hc, hf⟩ := Envelope.action f.toRingHom h continuous_of_discreteTopology
    f.commutes hfix
  apply prime_case w hw (Multiplicative (ZMod p)) _ B hi hs
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

end ScottishTwenty.Vertical
end
