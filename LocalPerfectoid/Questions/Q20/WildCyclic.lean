module
public import LocalPerfectoid.Questions.Q20.TailEnd

/-! # Uniform completion for cyclic actions of order p with cyclotomic coefficients -/

@[expose] public section
namespace ScottishTwenty.Wild
open TauCeti TauCeti.Huber TauCeti.Perfectoid Kummer

variable {p : ℕ} [hp : Fact p.Prime] {A B : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A]
    [T2Space A] [IsPerfectoidTateRing p A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B]
local notation "S" => powerBoundedSubring A
local notation "T" => plus A B
local notation "j" => algebraMap (S) (T)

/-- Wild ramification and fixed points on the spectrum are allowed. -/
theorem perfectoid_cyclic (hu : IsUnit (p : A)) (hs : SwanSeminormal B)
    (hi : Function.Injective (algebraMap A B)) (g : B →ₐ[A] B)
    (hf : ∀ b : B, g b = b → ∃ a, b = algebraMap A B a)
    (hg : ∀ z, g^[p] z = z) (ζ : S) (hz : ζ ^ p = 1)
    (ha : Associated ((ζ - 1) ^ (p - 1)) (p : S))
    (w : S) (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion B w p hw := by
  have hB : IsUnit (p : B) := by rw [← map_natCast (algebraMap A B)]; exact hu.map _
  let G := Tame.action g
  have hG : ∀ x : T, G^[p] x = x :=
    fun x ↦ Subtype.ext ((Tame.action_pow g x p).trans (hg _))
  have hF (x : T) (hx : G x = x) : ∃ a : S, x = j a := by
    obtain ⟨a, ha⟩ := hf x.val (congrArg Subtype.val hx)
    have ha' : IsIntegral (S) a := IsIntegral.tower_bot hi (by rw [← ha]; exact x.property)
    obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral ha'
    exact ⟨c, Subtype.ext (ha.trans (congrArg (algebraMap A B) hc.symm))⟩
  obtain ⟨D⟩ := data_of_integral p (S)
  choose r hr hd using Branch.parameter D hu ha
  obtain ⟨v, hv, hv', _⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (p := p) (R := A)
  apply completion_of_surjective B w hw v hv hv'
  intro x
  obtain ⟨y, hy⟩ := Tail.perfect D G hG hF hB (Tame.swan_plus hs) ζ hz r hr hd x
  refine ⟨y, dvd_trans ?_ hy⟩
  simpa only [parameter, map_pow, map_natCast] using map_dvd j hv'

end ScottishTwenty.Wild
end
