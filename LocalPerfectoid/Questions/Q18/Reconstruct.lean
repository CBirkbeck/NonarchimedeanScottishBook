module

public import LocalPerfectoid.Questions.Q18.Basis

/-! # Recovering integral monodromy from finite fibres -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Frames

open Matrix Topology Filter

variable {p d n : ℕ} [Fact p.Prime] {G : Type*} [Group G]

/-- The finite representation written in a given basis. -/
theorem coordinates {M : Type*} [AddCommGroup M] (e : Vectors p d n ≃+ M)
    (s : G → M ≃+ M) (s1 : ∀ v, s 1 v = v)
    (sm : ∀ g h v, s (g * h) v = s g (s h v)) :
    ∃ r : G →* BasisSet p d n, ∀ g v, s g (e v) = e (act (r g) v) := by
  choose r h using fun g ↦ exists_act ((e.trans (s g)).trans e.symm)
  have hr (g) (v) : s g (e v) = e (act (r g) v) := by
    rw [← h]; exact (e.apply_symm_apply _).symm
  refine ⟨⟨⟨r, ?_⟩, ?_⟩, hr⟩
  · apply act_ext
    intro v
    apply e.injective
    rw [← hr, act_one, s1]
  · intro g g'
    apply act_ext
    intro v
    apply e.injective
    rw [act_mul, ← hr, ← hr, ← hr, sm]

variable [TopologicalSpace G] {M : ℕ → Type*} [∀ n, AddCommGroup (M n)]

/-- Recover integral monodromy from finite abelian fibres and the action on
their elements. No compatible choice of frame is assumed. -/
theorem reconstruct (s : ∀ n, G → M n ≃+ M n) (s1 : ∀ n v, s n 1 v = v)
    (sm : ∀ n g h v, s n (g * h) v = s n g (s n h v))
    (hc : ∀ n g (v : M n), ∀ᶠ g' in 𝓝 g, s n g' v = s n g v)
    (f : ∀ n, M (n + 1) →+ M n) (hf : ∀ n, Function.Surjective (f n))
    (hs : ∀ n g v, f n (s (n + 1) g v) = s n g (f n v))
    (hM : ∀ n, Nonempty (Vectors p d n ≃+ M n)) :
    ∃ (ρ : G →* GL (Fin d) ℤ_[p]) (e : ∀ n, Vectors p d n ≃+ M n),
      (∀ i j, Continuous fun g ↦ ρ g i j) ∧
      (∀ n g v, s n g (e n v) = e n (act (reduce p d n (ρ g)) v)) ∧
      ∀ n v, f n (e (n + 1) v) = e n (modMap p n ∘ v) := by
  obtain ⟨e, he⟩ := compatible_bases f hf hM
  choose r hr using fun n ↦ coordinates (e n) (s n) (s1 n) (sm n)
  have h (n : ℕ) (g : G) : project p d n (n + 1) (Nat.le_succ _) (r (n + 1) g) = r n g := by
    apply act_ext
    intro v
    choose w hw using fun i ↦ ZMod.ringHom_surjective (modMap p n) (v i)
    have hw' : modMap p n ∘ w = v := funext hw
    have ha : modMap p n ∘ act (r (n + 1) g) w =
        act (project p d n (n + 1) (Nat.le_succ _) (r (n + 1) g)) (modMap p n ∘ w) := act_cast _ _ _
    apply (e n).injective
    rw [← hw', ← ha, ← he, ← hr, hs, he, hr]
  have hl (n : ℕ) (g : G) : ∀ᶠ t in 𝓝 g, r n t = r n g := by
    have hv : ∀ᶠ t in 𝓝 g, ∀ v, s n t (e n v) = s n g (e n v) :=
      eventually_all.mpr fun v ↦ hc n g _
    filter_upwards [hv] with t ht
    refine act_ext fun v ↦ (e n).injective ?_
    rw [← hr, ← hr, ht]
  obtain ⟨ρ, ha, hρ⟩ := integral_representation r h hl
  exact ⟨ρ, e, ha, fun n g v ↦ by rw [hρ, hr], he⟩

end ScottishEighteen.Frames
end
