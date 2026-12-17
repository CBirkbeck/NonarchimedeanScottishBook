module

public import LocalPerfectoid.Questions.Q20.TameAny

/-! # Sums of tame radicals, allowing arbitrary p-torsion -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tame
open TauCeti TauCeti.Huber TauCeti.Perfectoid Kummer

variable {A B : Type} [CommRing A] [CommRing B] {m p : ℕ} [hp : Fact p.Prime]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [Algebra A B] [Algebra.IsIntegral A B]
local notation "S₀" => powerBoundedSubring A
local notation "T₀" => plus A B
local notation "j" => algebraMap (S₀) (T₀)

theorem perfectoid_sum_any (hs : SwanSeminormal B) (hm : 0 < m) (hc : m.Coprime p)
    (h : ∀ b : T₀, ∃ (n : ℕ) (x : Fin n → T₀), (∑ i, x i) = b ∧
      ∀ i, ∃ f, x i ^ m = j f)
    (w : S₀) (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion B w p hw := by
  obtain ⟨π⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  obtain ⟨N, hN⟩ := radical_precision (S := S₀) p (swan_plus (A := A) hs) hm hc
  apply completion_of_bound π w hw (N := N)
  have hd : j (π.rootPB 0) ∣ (p : T₀) := by
    rw [← map_natCast j]
    exact map_dvd _ ((dvd_pow_self _ hp.out.ne_zero).trans (π.rootPB_pow_dvd 0))
  intro b
  obtain ⟨n, x, rfl, hx⟩ := h b
  choose y hy using fun i ↦ hN j (x i) (hx i).choose (hx i).choose_spec.symm
  exact ⟨∑ i, y i, hd.trans (sum_error x y hy)⟩

end ScottishTwenty.Tame
end
