module
public import LocalPerfectoid.Questions.Q20.CharacterMoment
public import LocalPerfectoid.Questions.Q20.TameGeneral
public import LocalPerfectoid.Questions.Q20.Residues

/-! # Tame radical decompositions after seminormalization -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tame
open Polynomial Function Finset TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {m : ℕ} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    [Algebra A B] [Algebra.IsIntegral A B] [Algebra B R]
    {a : A} {j : AdjoinRoot (X ^ m - C a) →ₐ[A] B}
local notation "ρ" => algebraMap B R
local notation "ι" => algebraMap A B

omit [Algebra.IsIntegral A B] in
lemma integral_moment {S : Type} [CommRing S] [Algebra S A] [Algebra S B] [IsScalarTower S A B]
    (hm : 0 < m) (z : R) (hw : z ^ m = 1)
    (F : Fin m → B →+* R) (hF : ∀ i a, F i (ι a) = ρ (ι a))
    (hi : Injective ρ) {x : B} (hx : IsIntegral S x)
    (k : ℕ) (b : B) (hb : ρ b = ∑ i, (z ^ i.val) ^ k * F i x) : IsIntegral S b := by
  let : Algebra S R := ((ρ).comp (algebraMap S B)).toAlgebra
  have : IsScalarTower S B R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  apply IsIntegral.tower_bot hi
  rw [hb]
  have hz : IsIntegral S z := IsIntegral.of_pow hm (by rw [hw]; exact isIntegral_one)
  apply (integralClosure S R).sum_mem
  intro i _
  let v : B →ₐ[S] R :=
    { F i with
      commutes' := fun s ↦ by
        change F i _ = ρ (algebraMap S B s)
        rw [IsScalarTower.algebraMap_apply S A B, hF] }
  exact ((hz.pow _).pow _).mul (hx.map v)

variable [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
local notation "S" => powerBoundedSubring A
local notation "T" => plus A B

theorem radical_sum_any (hs : SwanSeminormal B)
    (hi : Injective ι) (hm : 0 < m) (hc : m.Coprime p) (hj : SwanMap j.toRingHom)
    (b : T) :
    ∃ x : Fin m → T, (∑ i, x i) = b ∧ ∀ i, ∃ f, x i ^ m = algebraMap (S) (T) f := by
  have : NeZero m := ⟨hm.ne'⟩
  have : IsReduced B := reduced_of_swan hs
  have : IsIntegrallyClosedIn B B :=
    isIntegrallyClosedIn_iff.mpr ⟨fun _ _ h ↦ h, fun {_} _ ↦ ⟨_, rfl⟩⟩
  have huT : IsUnit (m : T) := by
    rw [← map_natCast (algebraMap (S) (T))]
    exact (unit_order («S» := (S)) hm hc).map _
  have hmB : IsUnit (m : B) := by rw [← map_natCast (T).val]; exact huT.map _
  obtain ⟨R, _, _, _, _, z, hBR, hR, _, hw, hz⟩ := characters (B := B) (p := 1) (by simp) hm hmB
  obtain ⟨F, hF, ht, hl⟩ := lifts hj hs hBR hR z hw hz
  obtain ⟨v, hv⟩ := huT.dvd (a := b)
  choose y hy using hl v.val
  have hy' := integral_moment hm z hw F hF hBR
    (show IsIntegral (S) v.val from v.property)
  let x : Fin m → T := fun i ↦ ⟨y i.val, hy' _ _ (hy _)⟩
  refine ⟨x, ?_, ?_⟩
  · apply Subtype.ext
    change (T).val _ = (T).val b
    rw [map_sum, hv, map_mul, map_natCast]
    exact (Fin.sum_univ_eq_sum_range y m).trans (invert hj z hz F hF ht v.val y hy hBR)
  intro i
  have hmR : IsUnit (m : R) := by rw [← map_natCast (algebraMap B R)]; exact hmB.map _
  obtain ⟨c, hc⟩ := descend_moment hj z hw hz F hF ht hmR hBR hi
    (Laurent.perfectoid_swan (p := p)) (Descent.perfect_residue p) v.val _ _ (hy i.val)
  have hci : IsIntegral (S) c := IsIntegral.tower_bot hi
    (by rw [← hc]; exact (hy' _ _ (hy i.val)).pow _)
  obtain ⟨d, hd⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hci
  exact ⟨d, Subtype.ext (hc.trans (congrArg (ι) hd.symm))⟩

theorem radical_sum (_hu : IsUnit (p : A)) (hs : SwanSeminormal B)
    (hi : Injective ι) (hm : 0 < m) (hc : m.Coprime p) (hj : SwanMap j.toRingHom)
    (b : T) :
    ∃ x : Fin m → T, (∑ i, x i) = b ∧ ∀ i, ∃ f, x i ^ m = algebraMap (S) (T) f := by
  exact radical_sum_any (p := p) hs hi hm hc hj b

end ScottishTwenty.Tame
end
