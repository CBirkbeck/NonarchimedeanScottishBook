module

public import LocalPerfectoid.Questions.Q40.WeightSections
import LocalPerfectoid.Questions.Q18.EighteenIntegral

/-! # Frobenius lifting for homogeneous sections on a torus torsor

Each Laurent weight may require its own sections of an invertible module and
its dual. Only their pairings must be integral. The proof uses the partition
of unity modulo p obtained by taking p-th powers of the pairings.
-/

@[expose] public section
noncomputable section
namespace ScottishForty.Monomial
open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {R B : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] [CompleteSpace B] [T2Space B] [IsUniform B]
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidTateRing p R]
    (ρ : R →+* B) (hρ : Continuous ρ)

local notation "T" => powerBoundedSubring B

private theorem add_roots {A : Type} [CommRing A] {d : A} (hd : d ∣ (p:A))
    {ι : Type} [Fintype ι] (x : ι → A)
    (h : ∀ i, ∃ z, d ∣ x i - z^p) :
    ∃ z, d ∣ (∑ i, x i) - z^p := by
  choose z hz using h
  refine ⟨∑ i, z i,?_⟩
  rw [← sub_sub_sub_cancel_right _ _ (∑ i, z i ^ p),← Finset.sum_sub_distrib]
  exact dvd_sub (Finset.dvd_sum fun i _ ↦ hz i)
    (hd.trans (ScottishEighteen.sum_pow_dvd p z))

include hρ in
/-- A term of weight p times a character. Contracting with the p-th powers
of opposite sections gives scalars. No global basis or bound on the
individual sections is required. -/
theorem root_of_dual_frame (π : PseudoUniformizerRoots p R) (x : T)
    {ι : Type} [Fintype ι] (u v : ι → B) (h : ∑ i, u i * v i = 1)
    (hb : ∀ i, IsPowerBounded (u i * v i)) (hc : ∀ i, x.val * v i ^ p ∈ ρ.range) :
    ∃ z : T, bounded ρ hρ (π.rootPB 0) ∣ x-z^p := by
  let w : ι → T := fun i ↦ ⟨u i * v i,mem_powerBoundedSubring.mpr (hb i)⟩
  have hw : ∑ i, w i = 1 := by
    apply Subtype.ext
    change (T).subtype _ = (T).subtype 1
    rw [map_sum, map_one]
    exact h
  have hd := map_dvd (bounded ρ hρ) (π.rootPB_pow_dvd 1)
  rw [π.rootPB_succ_pow 0,map_natCast] at hd
  have ha (i : ι) : ∃ z : T, bounded ρ hρ (π.rootPB 0) ∣ x*w i^p - z^p := by
    obtain ⟨a,ha⟩ := hc i
    apply root_of_weight p ρ hρ π _ a (u i)
    change x.val * (u i * v i)^p = _
    rw [mul_pow,ha,mul_assoc,mul_comm (v i ^ p)]
  obtain ⟨z,hz⟩ := add_roots p hd (fun i ↦ x * w i^p) ha
  have hs := dvd_mul_of_dvd_right (hd.trans (ScottishEighteen.sum_pow_dvd p w)) x
  rw [hw,one_pow,mul_sub,mul_one,Finset.mul_sum] at hs
  refine ⟨z,?_⟩
  rw [← sub_add_sub_cancel x (∑ i, x*w i^p) (z^p)]
  exact dvd_add hs hz

include hρ in
/-- Laurent criterion with a separate finite dual frame for each summand.
For a torus torsor the coefficients are taken on the perfectoid limit of
the base tower, and the pairings come from integral invertible modules. -/
theorem perfectoid_of_dual_frames
    (hd : Dense {x : T | ∃ (n : ℕ) (y : Fin n → T), x = ∑ i, y i ∧
      ∀ i, ∃ (m : ℕ) (u v : Fin m → B), (∑ j, u j * v j = 1) ∧
        (∀ j, IsPowerBounded (u j * v j)) ∧ ∀ j, (y i).val * v j ^ p ∈ ρ.range}) :
    IsPerfectoidTateRing p B := by
  obtain ⟨π⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := R)
  apply perfectoid_of_dense_roots p ρ hρ π
  apply hd.mono
  rintro x ⟨_,y,rfl,hy⟩
  have hd' := map_dvd (bounded ρ hρ) (π.rootPB_pow_dvd 1)
  rw [π.rootPB_succ_pow 0,map_natCast] at hd'
  apply add_roots p hd' y
  intro i
  obtain ⟨_,u,v,h,hb,hc⟩ := hy i
  exact root_of_dual_frame p ρ hρ π (y i) u v h hb hc

end ScottishForty.Monomial
end
