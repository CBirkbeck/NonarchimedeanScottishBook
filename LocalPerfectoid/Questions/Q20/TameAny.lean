module

public import LocalPerfectoid.Questions.Q20.TameBound

/-! # Perfectoid completion for tame cyclic actions with arbitrary p-torsion -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tame
open TauCeti TauCeti.Huber TauCeti.Perfectoid Kummer

variable {B : Type} [CommRing B] {m p : ℕ} [hp : Fact p.Prime]
variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [Algebra A B] [Algebra.IsIntegral A B]
local notation "S₀" => powerBoundedSubring A
local notation "T₀" => plus A B

local notation "j" => algebraMap (S₀) (T₀)

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A] in
/-- A uniform nilpotence bound on the error suffices at one regular parameter. -/
theorem completion_of_bound (π : PseudoUniformizerRoots p A)
    (w : S₀) (hw : IsPseudoUniformizer (w : A)) {N : ℕ}
    (h : ∀ b : T₀, ∃ c : T₀, j (π.rootPB 0) ∣ (b - c ^ p) ^ (p ^ N)) :
    PerfectoidCompletion B w p hw := by
  apply completion_of_surjective B w hw (π.rootPB 1)
    (by rw [π.coe_rootPB]; exact π.isPseudoUniformizer_root _) (π.rootPB_pow_dvd _)
  rw [parameter, ← map_pow, π.rootPB_succ_pow]
  have hd : j (π.rootPB 0) ∣ (p : T₀) := by
    rw [← map_natCast j]
    exact map_dvd _ ((dvd_pow_self _ hp.out.ne_zero).trans (π.rootPB_pow_dvd 0))
  apply Split.change_precision (u := j (π.rootPB (N + 1))) hd _ (p ^ N)
  · rw [← map_pow, π.rootPB_succ_pow, ← map_pow, π.rootPB_pow]
  rw [← map_pow, π.rootPB_succ_pow]
  have hu : IsUnit (algebraMap (T₀) B (j (π.rootPB N))) := by
    change IsUnit (algebraMap A B (π.rootPB N).val)
    rw [π.coe_rootPB]
    exact (π.isPseudoUniformizer_root _).isUnit.map _
  intro b
  obtain ⟨c, hc⟩ := h b
  refine ⟨c, (IsIntegrallyClosedIn.pow_dvd_pow_iff (pow_ne_zero N hp.out.ne_zero) hu).mp ?_⟩
  rwa [← map_pow, π.rootPB_pow]

/-- No restriction on p in the Tate ring. The cyclic order must be prime to p. -/
theorem perfectoid_tame_any (hs : SwanSeminormal B)
    (hi : Function.Injective (algebraMap A B)) (g : B →ₐ[A] B)
    (hf : ∀ b : B, g b = b → ∃ a, b = algebraMap A B a)
    (hm : 0 < m) (hc : m.Coprime p) (hg : ∀ z, g^[m] z = z)
    (w : S₀) (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion B w p hw := by
  have h : ∀ x : T₀, (action g)^[m] x = x :=
    fun x ↦ Subtype.ext ((action_pow g x m).trans (hg _))
  have := root_perfectoid A hm.ne' hc
  have := reduced_of_swan hs
  obtain ⟨π⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  have hd : j (π.rootPB 0) ∣ (p : T₀) := by
    rw [← map_natCast j]
    exact map_dvd _ ((dvd_pow_self _ hp.out.ne_zero).trans (π.rootPB_pow_dvd 0))
  have hu : IsUnit (algebraMap (T₀) B (j (π.rootPB 0))) := by
    change IsUnit (algebraMap A B (π.rootPB 0).val)
    rw [π.coe_rootPB]
    exact (π.isPseudoUniformizer_root _).isUnit.map _
  have hfix : ∀ x : T₀, action g x = x → ∃ a : S₀, j a = x := by
    intro x hx
    obtain ⟨a, ha⟩ := hf x.val (congrArg Subtype.val hx)
    have ha' : IsIntegral (S₀) a := IsIntegral.tower_bot hi (by rw [← ha]; exact x.property)
    obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral ha'
    exact ⟨c, Subtype.ext ((congrArg (algebraMap A B) hc).trans ha.symm)⟩
  obtain ⟨N, hN⟩ := cyclic_bound p _ hd hu (swan_plus hs) (action g) hm hc h hfix
  exact completion_of_bound π w hw hN

end ScottishTwenty.Tame
end
