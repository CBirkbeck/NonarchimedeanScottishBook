module
public import LocalPerfectoid.Questions.Q20.AffineOrder
public import LocalPerfectoid.Questions.Q20.AffineData
public import LocalPerfectoid.Questions.Q20.SwanObject

/-! # Faithfully adjoining cyclotomic labels to arbitrary reduced rings -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable.Radical
open Function Finset Polynomial

variable {m : ℕ} [NeZero m] {R K : Type} [CommRing R] [CommRing K]

omit [NeZero m] in
lemma root_map (f : R →+* K) (x : R) :
    f (eval x (cyclotomic m R)) = eval (f x) (cyclotomic m K) := by
  rw [← eval_map_apply, map_cyclotomic]

theorem characters_any (m : ℕ) [NeZero m] (B : Type) [CommRing B] [IsReduced B] :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra B R) (_ : IsReduced R) (z : R),
      Injective (algebraMap B R) ∧ z ^ m = 1 ∧
      ∀ u : (ZMod m)ˣ, (cyclotomic m R).IsRoot (z ^ u.val.val) := by
  let K (q : PrimeSpectrum B) := AlgebraicClosure q.asIdeal.ResidueField
  let R := ∀ q, K q
  have ex (q : PrimeSpectrum B) : ∃ z, (cyclotomic m (K q)).IsRoot z := by
    apply IsAlgClosed.exists_root
    rw [degree_cyclotomic]
    exact (WithBot.coe_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))).ne'
  choose z hz using ex
  let ψ := RingHom.pi fun q : PrimeSpectrum B ↦ (algebraMap q.asIdeal.ResidueField (K q)).comp
    (algebraMap B q.asIdeal.ResidueField)
  let := ψ.toAlgebra
  refine ⟨R, inferInstance, this, inferInstance, z, ?_, ?_, ?_⟩
  · intro x y he
    apply SwanAscent.faithful
    funext q
    have : q.val.IsPrime := q.property
    let Q : PrimeSpectrum B := ⟨q.val, q.property⟩
    exact (algebraMap Q.asIdeal.ResidueField (K Q)).injective (congrFun he Q)
  · funext q
    obtain ⟨n, hn, he, _⟩ := effective m (K q)
    change (z q) ^ m = 1
    obtain ⟨k, hk⟩ := hn
    rw [hk, pow_mul, ((he _).mp (hz q)).pow_eq_one, one_pow]
  · intro u
    funext q
    let f := Pi.evalRingHom K q
    change f (eval (z ^ u.val.val) (cyclotomic m R)) = 0
    rw [root_map, map_pow]
    exact coprime_power (hz q) u

omit [NeZero m] in
lemma shifted_root (z : R)
    (hz : ∀ u : (ZMod m)ˣ, (cyclotomic m R).IsRoot (z ^ u.val.val)) :
    (cyclotomic m (Aff m → R)).IsRoot (shifted z) := by
  funext s
  let f := Pi.evalRingHom (fun _ : Aff m ↦ R) s
  change f (eval (shifted z) (cyclotomic m (Aff m → R))) = 0
  rw [root_map]
  exact hz s.u

end ScottishTwenty.Solvable.Radical
end
