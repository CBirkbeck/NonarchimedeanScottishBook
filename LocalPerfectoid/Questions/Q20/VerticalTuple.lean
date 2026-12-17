module

public import LocalPerfectoid.Questions.Q20.CollisionRoot
public import LocalPerfectoid.Questions.Q20.OrbitRoot
public import LocalPerfectoid.Questions.Q20.TupleAction

/-! # Vertical reduced fibres of the equivariant collision ring -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary

open Descent TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {P : Type} [CommRing P]

private theorem fixed_radical (G : Type) [Group G] [Fintype G] [MulSemiringAction G P]
    (p : ℕ) (x : FixedPoints.subring P G)
    (hx : x.val ∈ (Ideal.span {(p : P)}).radical) :
    x ∈ (Ideal.span {(p : FixedPoints.subring P G)}).radical := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hm
  have he (g : G) : x.val ^ m = (p : P) * (g • b) := by
    have h := congrArg (MulSemiringAction.toRingHom G P g) hb
    rw [map_pow, map_mul, map_natCast, MulSemiringAction.toRingHom_apply,
      show g • x.val = x.val from x.property g] at h
    exact h
  let b' : FixedPoints.subring P G := ⟨∏ g : G, g • b, fun g ↦ by
    change MulSemiringAction.toRingHom G P g _ = _
    rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun i ↦ (mul_smul g i b).symm⟩
  refine ⟨m * Fintype.card G, Ideal.mem_span_singleton.mpr ?_⟩
  apply (dvd_pow_self _ (Fintype.card_pos (α := G)).ne').trans
  refine ⟨b', Subtype.ext ?_⟩
  rw [pow_mul]
  change (x.val ^ m) ^ Fintype.card G = (p : P) ^ Fintype.card G * ∏ g : G, g • b
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] using
    congrArg (fun z : G → P ↦ ∏ g : G, z g) (funext he)

variable {A G Λ : Type} [CommRing A] [Algebra A P] [Group G] [Fintype G]
    [MulSemiringAction G P] [SMulCommClass G A P] [MulAction G Λ]
    {t : Λ → P}

def fixedToTuple (A : Type) [CommRing A] [Algebra A P] [SMulCommClass G A P]
    (ht : ∀ (g : G) i, g • t i = t (g • i)) :
    letI := tupleAction ht
    FixedPoints.subring (collision t) G →+* tuples A G t := by
  letI := tupleAction ht
  exact {
    toFun x := ⟨x.val.val, tuple_of_fixed A x.val.property
      (fun g ↦ congrArg Subtype.val (show g • x.val = x.val from x.property g))⟩
    map_add' _ _ := rfl
    map_mul' _ _ := rfl
    map_one' := rfl
    map_zero' := rfl }

private theorem map_congruence {D E : Type} [CommRing D] [CommRing E]
    (φ : D →+* E) (p : ℕ) (z u : D)
    (h : z - u ^ p ∈ (Ideal.span {(p : D)}).radical) :
    φ z - (φ u) ^ p ∈ (Ideal.span {(p : E)}).radical := by
  obtain ⟨m, hm⟩ := h
  have heq := map_dvd φ (Ideal.mem_span_singleton.mp hm)
  rw [map_natCast, map_pow, map_sub, map_pow] at heq
  exact ⟨m, Ideal.mem_span_singleton.mpr heq⟩

variable (p : ℕ) [hp : Fact p.Prime] [Fintype Λ]

theorem vertical_of_roots
    (hroot : ∀ b : P, ∃ y : P, (p : P) ∣ b - y ^ p)
    (hS : ∀ J : Ideal P, J.IsRadical → SwanSeminormal (P ⧸ J))
    (ht : ∀ (g : G) i, g • t i = t (g • i)) (x : tuples A G t) :
    ∃ y : tuples A G t, x - y ^ p ∈ (Ideal.span {(p : tuples A G t)}).radical := by
  let _ := tupleAction ht
  let U := FixedPoints.subring (collision t) G
  let z : U := ⟨⟨x.val, x.property.1⟩, fun g ↦ Subtype.ext (turn_fixed A x.property g)⟩
  obtain ⟨b, hb, he⟩ := orbit_root G p (collision_root p hroot hS t) z.val z.property
  let u : U := ⟨b, hb⟩
  let φ : U →+* tuples A G t := fixedToTuple A ht
  exact ⟨φ u, map_congruence φ p z u (fixed_radical G p (z - u ^ p) he)⟩

variable [UniformSpace P] [IsUniformAddGroup P] [IsTopologicalRing P]
    [IsTateRing P] [CompleteSpace P] [T2Space P] [IsPerfectoidTateRing p P]

/-- Scaling by a pth power of a unit transfers the algebraic congruence
on power-bounded elements to all elements. -/
theorem tate_lift_mod_p (x : P) : ∃ y : P, (p : P) ∣ x - y ^ p := by
  obtain ⟨π⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := P)
  have h :=
    (π.isPseudoUniformizer_root_zero.isTopologicallyNilpotent.pow hp.out.ne_zero).mul_const x
  rw [zero_mul] at h
  obtain ⟨n, hn⟩ := (h.eventually_mem ((isOpen_powerBoundedSubring _).mem_nhds (zero_mem _))).exists
  let u := π.unitRoot 0 ^ n
  have hu : (u : P) ^ p * x ∈ powerBoundedSubring P := by
    unfold u
    rw [Units.val_pow_eq_pow_val, π.coe_unitRoot, pow_right_comm]
    exact hn
  obtain ⟨b, hb⟩ := IsIntegralPerfectoid.exists_natCast_dvd_sub_pow
    (p := p) (⟨_, hu⟩ : powerBoundedSubring P)
  have he := map_dvd (powerBoundedSubring P).subtype hb
  rw [map_natCast, map_sub, map_pow] at he
  change (p : P) ∣ (u : P) ^ p * x - b.val ^ p at he
  have hm := dvd_mul_of_dvd_right he ((↑u⁻¹ : P) ^ p)
  rw [mul_sub, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul, ← mul_pow] at hm
  exact ⟨_, hm⟩

/-- Frobenius is surjective on the reduced special fibre of the actual
equivariant collision algebra, with arbitrary p-torsion allowed. -/
theorem vertical_tuple
    (hS : ∀ J : Ideal P, J.IsRadical → SwanSeminormal (P ⧸ J))
    (ht : ∀ (g : G) i, g • t i = t (g • i)) (x : tuples A G t) :
    ∃ y : tuples A G t, x - y ^ p ∈ (Ideal.span {(p : tuples A G t)}).radical :=
  vertical_of_roots p (tate_lift_mod_p p) hS ht x

end ScottishTwenty.Ordinary
end
