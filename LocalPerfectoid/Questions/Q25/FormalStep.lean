module

public import LocalPerfectoid.Questions.Q25.DigitTest

/-! # An approximate Frobenius factorisation on any formal model suffices -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Digits

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped NormedField Valued

variable {K A I : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    [Fintype I] (hA : IsAffinoidAlgebra K A) (π : ↥(Disc.Tate I K) →ₐ[K] A)
    (hπ : Surjective π) (f : A →ₐ[K] A) (hf : f.Finite)
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]

local notation "T" => Disc.Tate I K
local notation "T°" => powerBoundedSubring T
local notation "φ" => π.powerBoundedMap isAffinoidAlgebra_tate hA
local notation "ι" => RingHom.comp (φ) (Disc.constant (I := I) (K := K))
local notation "σ" => f.powerBoundedMap hA hA

/-- Each iteration of a single approximate factorisation on the coordinates
gains one level of the recursive test on *all* integral Tate series. -/
theorem step (d : 𝒪[K]) (hd : 0 < ‖(d : K)‖) (hp' : ‖(p : K)‖ ≤ ‖(d : K)‖)
    (m : ℕ) (hm : ∀ i : I, ∃ y z : T°,
      (σ ^ m) ((φ) (Disc.coord (K := K) i)) = (φ y) ^ p + (ι) d * (φ z))
    (n : ℕ) (x : T°) : Digits p ((ι) d) n ((σ ^ (n * m)) (φ x)) := by
  have hσ (a : 𝒪[K]) : σ ((ι) a) = (ι) a :=
    Subtype.ext (by rw [AlgHom.coe_powerBoundedMap, val, f.commutes])
  have hdiv := scalar_div p hp'
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    have hpos : 0 < ‖((d ^ (n + 1) : 𝒪[K]) : K)‖ := by
      rw [Subring.coe_pow, norm_pow]
      exact pow_pos hd _
    refine generate p (ι) d (scalar_roots p hdiv) hdiv Disc.constant (φ) σ
      (fun _ ↦ rfl) hσ Disc.coord _ _ (Disc.generate _ hpos) ?_ x
    intro i
    obtain ⟨y, z, he⟩ := hm i
    refine ⟨_, _, ih y, ih z, ?_⟩
    rw [Nat.succ_mul, pow_add]
    change (σ ^ (n * m)) ((σ ^ m) _) = _
    rw [he, map_add, map_mul, map_pow, show (σ ^ (n * m)) ((ι) d) = (ι) d by
      rw [RingHom.coe_pow, iterate_fixed (hσ d)]]

include hπ hf in
/-- A finite presentation test accepting nonreduced special fibres.
The witnesses on the right are integral *Tate* series. We only use the
formula on the coordinates at one iterate. -/
theorem of_formal_step (m : ℕ) (hm : ∀ i : I, ∃ y z : T°, ‖(z : T)‖ < 1 ∧
      (σ ^ m) ((φ) (Disc.coord (K := K) i)) = (φ y) ^ p + φ z) :
    AffinoidLimit f.toRingHom p := by
  choose y z hz he using hm
  let hT : IsAffinoidAlgebra K T := isAffinoidAlgebra_tate
  let g : Option I → ℝ := fun o ↦ o.elim ‖(p : K)‖ fun i ↦ ‖(z i : T)‖
  let r := Finset.univ.sup' Finset.univ_nonempty g
  have hr : r < 1 := by
    refine (Finset.sup'_lt_iff _).mpr ?_
    rintro (_ | i) _
    · exact IsPerfectoidField.norm_natCast_lt_one p K
    · exact hz i
  obtain ⟨a, ha, hb, hc⟩ := NormedField.exists_lt_norm_pow_of_forall_exists_one_lt_norm_lt
    (𝕜 := K) (fun _ ↦ IsPerfectoidField.exists_one_lt_norm_lt p) hr 1
  rw [pow_one] at hc
  have hu (o : Option I) : g o < ‖a‖ := (Finset.le_sup' g (Finset.mem_univ o)).trans_lt hc
  obtain ⟨N, hN⟩ := bound hA π hπ _ hb
  obtain ⟨t, ht⟩ := scale p a (hu none) hb (N + 1)
  let d := t ^ (p ^ (N + 1))
  have hd : 0 < ‖(d : K)‖ := ha.trans_eq ht.symm
  have hp' : ‖(p : K)‖ ≤ ‖(d : K)‖ := (hu none).le.trans_eq ht.symm
  apply (criterion hA π f hf p N t d rfl hd (ht.trans_lt hb) hp' (hN _ hd ht.le)).1.mpr
  refine ⟨(N + 1) * m, fun i ↦ step hA π f p d hd hp' m ?_ _ _⟩
  intro j
  obtain ⟨b, hb'⟩ := Affinoid.divides hT _ hd (Disc.constant d) (Disc.constant_coe d) (z j)
    ((hT.supSeminorm_le_norm _).trans ((hu (some j)).le.trans_eq ht.symm))
  exact ⟨y j, b, by rw [he, hb', map_mul]; rfl⟩

end ScottishTwentyFive.Eventual.Digits
end
