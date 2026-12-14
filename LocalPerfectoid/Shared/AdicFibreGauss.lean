module

public import LocalPerfectoid.Shared.AdicFibrePushout
public import TauCeti.RingTheory.Huber.Pair.PowerBounded
import Mathlib.Tactic.Linarith

/-!
# The completed fibres of the nonperfect Gauss subring

For every continuous map from the perfect base to a perfect complete valued Tate field,
every completed pushout of Huber pairs is perfect. The proof deals separately with the
zero and nonzero values of the parameter. In the first case the map out of B factors through
the valued field, in the second through D by the conductor. Neither argument presumes
reducedness of the target.
-/

@[expose] public section
namespace LocalPerfectoid.Fibres
noncomputable section

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum LocalPerfectoid.Sparse

variable {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
  (g : GaussMap K ℚ F) {p : ℕ} [Fact p.Prime]

def baseT (p : ℕ) : A g p := ⟨g.X 2, disc_X g (base_two p)⟩

section Origin

variable {H : Type} [Field H]

theorem zero_even_base (f : A g p →+* H) (hf : f (baseT g p) = 0)
    (q : ℚ) (hq : 0 < q) (he : Base p q) :
    f ⟨g.X q,disc_X g he⟩ = 0 := by
  obtain ⟨k,n,hn⟩ := he.2.degree (by positivity)
  have hp : 0 < (p:ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero, Nat.cast_pow] at hn
    exact (ne_of_gt (by positivity)) hn
  have heq : (⟨g.X q,disc_X g he⟩ : A g p) ^ (p^k) = baseT g p ^ n := by
    apply Subtype.ext
    change g.X q ^ (p^k) = g.X 2 ^ n
    rw [X_pow, X_pow]
    congr 1
    linarith
  apply IsNilpotent.eq_zero
  exact ⟨p^k,by rw [← map_pow,heq,map_pow,hf,zero_pow hn0]⟩

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [Valued H Γ] [IsTateRing H]
  [CompleteSpace H] {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
  [IsTopologicalRing E] [IsHuberRing E] [T2Space E] [Nontrivial E]

theorem factor_origin (hp : Odd p) (f : A g p →+* H) (hf : f (baseT g p) = 0)
    (a : B g p →+* E) (ha : Continuous a) (j : H →+* E) (hj : Continuous j)
    (h : ∀ x, a (i g p x) = j (f x)) :
    ∃ k : B g p →+* H, Continuous k ∧ j.comp k = a := by
  have hz (q : ℚ) (hq : 0 < q) (he : Base p q) : a (even g he) = 0 := by
    change a (i g p ⟨g.X q,disc_X g he⟩) = 0
    rw [h, zero_even_base g f hf q hq he, map_zero]
  apply factor_valued a ha j hj
  let S := j.range.comap a
  have hc : IsClosed (S : Set (B g p)) := (valued_closed j hj).preimage ha
  have he : (i g p).range ≤ S := by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x, (h x).symm⟩
  refine generate g hp S hc he ?_
  intro q hq hq' h'
  change a (mono g h') ∈ j.range
  rw [zero_odd g a hz q hq hq' h']
  exact j.range.zero_mem

end Origin

section Pushout

variable [CharP K p] [PerfectRing K p] [CharP F p] [CompleteSpace F] [IsUltrametricDist F]
  [IsHuberRing (A g p)] [IsHuberRing (B g p)]
  {H : Type} [Field H] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [Valued H Γ]
  [IsTateRing H] [CompleteSpace H] [CharP H p] [PerfectRing H p]
  {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
  [IsTopologicalRing E] [IsHuberRing E] [CompleteSpace E] [T2Space E]
  {P : Pair (A g p)} {Q : Pair (B g p)} {U : Pair H} {W : Pair E}

/-- The completed pushout is perfect, for any compatible choices of rings
of integral elements on all four vertices. -/
theorem gauss_perfect_pushout (hp : Odd p) {u : Pair.Hom P Q} (hu : u.toRingHom = i g p)
    {f : Pair.Hom P U} {a : Pair.Hom Q W} {j : Pair.Hom U W}
    (h : IsCompletedPushout u f a j) : PerfectRing E p := by
  rcases subsingleton_or_nontrivial E with he|he
  · exact ⟨Function.bijective_of_subsingleton _⟩
  have := base_perfect g p
  have : CharP (A g p) p :=
    ((A g p).subtype.charP_iff (A g p).subtype_injective p).mpr inferInstance
  have hab (x : A g p) : a.toRingHom (i g p x) = j.toRingHom (f.toRingHom x) := by
    simpa only [Pair.Hom.toRingHom_comp, RingHom.comp_apply, hu] using
      DFunLike.congr_fun (congrArg Pair.Hom.toRingHom h.condition) x
  apply perfect_pushout h
  · by_cases ht : f.toRingHom (baseT g p) = 0
    · obtain ⟨k,hk,hkj⟩ := factor_origin g hp f.toRingHom ht a.toRingHom
        a.continuous_toRingHom j.toRingHom j.continuous_toRingHom hab
      exact hasRoot_of_factor p a k hk _ j.continuous_toRingHom hkj
    · have huT : IsUnit (a.toRingHom (T g p)) := by
        change IsUnit (a.toRingHom (i g p (baseT g p)))
        rw [hab]
        exact (isUnit_iff_ne_zero.mpr ht).map j.toRingHom
      obtain ⟨k,hk,hka⟩ := factor g a.toRingHom a.continuous_toRingHom huT
      let _ := tate g (Full p)
      let _ := (poly g (Full p)).isClosed_topologicalClosure.completeSpace_coe
      have : CharP (D g p) p :=
        ((D g p).subtype.charP_iff (D g p).subtype_injective p).mpr inferInstance
      have := full_perfect g p
      have hi : Isometry (Subring.inclusion (le_BD g p)) :=
        Isometry.of_dist_eq fun _ _ => rfl
      exact hasRoot_of_factor p a _ hi.continuous k hk hka
  · exact hasRoot_of_factor p j (RingHom.id H) continuous_id _ j.continuous_toRingHom rfl

end Pushout

end
end LocalPerfectoid.Fibres
