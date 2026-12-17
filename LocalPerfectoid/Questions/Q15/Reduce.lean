module
public import LocalPerfectoid.Questions.Q15.Chains

/-! # Reductions of approximate kernels of a single row -/

@[expose] public section
noncomputable section
namespace ScottishFifteen

variable {A V : Type} [CommRing A] [CommRing V] {n : ℕ}

def red (φ : A →+* V) (n : ℕ) : (Fin n → A) →ₛₗ[φ] (Fin n → V) where
  toFun x := fun i ↦ φ (x i)
  map_add' x y := funext fun i ↦ map_add φ (x i) (y i)
  map_smul' a x := funext fun i ↦ map_mul φ a (x i)

theorem red_surj {φ : A →+* V} [RingHomSurjective φ] (n : ℕ) :
    Function.Surjective (red φ n) := by
  intro v
  choose x hx using fun i ↦ RingHomSurjective.is_surjective (σ := φ) (v i)
  exact ⟨x, funext hx⟩

theorem red_zero {φ : A →+* V} {π : A} (hφ : ∀ a, φ a = 0 ↔ π ∣ a)
    {x : Fin n → A} (hx : red φ n x = 0) : ∃ z, x = π • z := by
  choose z hz using fun i ↦ (hφ (x i)).mp (congrFun hx i)
  exact ⟨z, funext hz⟩

variable (φ : A →+* V) [RingHomSurjective φ] (π : A) (f : (Fin n → A) →ₗ[A] A)

/-- Reductions of vectors killed by the row modulo the indicated positive power. -/
def layers (s : ℕ) : Submodule V (Fin n → V) :=
  (Submodule.comap f (Ideal.span {π ^ (s + 1)})).map (red φ n)

theorem mem_layers (s : ℕ) (x : Fin n → V) :
    x ∈ layers φ π f s ↔ ∃ y, π ^ (s + 1) ∣ f y ∧ red φ n y = x := by
  rw [layers, Submodule.mem_map]
  exact exists_congr fun y ↦ and_congr_left' Ideal.mem_span_singleton

theorem layers_anti : Antitone (layers φ π f) := by
  intro s t h x hx
  obtain ⟨y, hy, rfl⟩ := (mem_layers φ π f t x).mp hx
  exact (mem_layers φ π f s _).mpr
    ⟨y, (pow_dvd_pow π (Nat.add_le_add_right h 1)).trans hy, rfl⟩

omit [RingHomSurjective φ] in
theorem row_red (x : Fin n → A) :
    Fintype.linearCombination V (fun i : Fin n ↦ φ (f (Pi.single i 1))) (red φ n x) =
      φ (f x) := by
  have he : x = ∑ i : Fin n, x i • (Pi.single i 1 : Fin n → A) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv => rhs; rw [he]
  rw [map_sum, map_sum, Fintype.linearCombination_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, smul_eq_mul, map_mul]; rfl

/-- The finite-level calculation needs coherence only on the residue ring. -/
theorem layers_fg [TauCeti.IsCoherentRing V] (hr : π ∈ nonZeroDivisors A)
    (hφ : ∀ a, φ a = 0 ↔ π ∣ a) (s : ℕ) : (layers φ π f s).FG := by
  have hker : Ideal.span {π} = φ.ker :=
    Ideal.ext fun a ↦ Ideal.mem_span_singleton.trans (hφ a).symm
  have hs := RingHomSurjective.is_surjective (σ := φ)
  have : TauCeti.IsCoherentRing (A ⧸ Ideal.span {π}) :=
    ((Ideal.quotEquivOfEq hker).trans
    (RingHom.quotientKerEquivOfSurjective hs)).isCoherentRing_iff.mpr
      inferInstance
  let I := Ideal.span {π ^ (s + 1)}
  let q := Ideal.Quotient.mk I
  have : TauCeti.IsCoherentRing (A ⧸ I) :=
    TauCeti.IsCoherentRing.quotient_span_singleton_pow hr (s + 1)
  let g := Fintype.linearCombination (A ⧸ I) (fun i : Fin n ↦ q (f (Pi.single i 1)))
  let r := Ideal.Quotient.lift I φ fun a ha ↦
    (hφ a).mpr ((dvd_pow_self π (Nat.succ_ne_zero s)).trans (Ideal.mem_span_singleton.mp ha))
  have : RingHomSurjective r := ⟨fun v ↦ by
    obtain ⟨x, rfl⟩ := hs v
    exact ⟨q x, rfl⟩⟩
  have : RingHomSurjective q := ⟨Ideal.Quotient.mk_surjective⟩
  have he : layers φ π f s = g.ker.map (red r n) := by
    ext x
    rw [mem_layers, Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨red q n y, LinearMap.mem_ker.mpr ?_, rfl⟩
      exact (row_red q f y).trans (Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr hy))
    rintro ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := red_surj (φ := q) n y
    refine ⟨z, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ?_), rfl⟩
    exact (row_red q f z).symm.trans (LinearMap.mem_ker.mp hy)
  rw [he]
  exact (Module.isCoherent_iff_forall_fg_ker.mp (inferInstance : TauCeti.IsCoherentRing (A ⧸ I))).2
    n g |>.map _

end ScottishFifteen
end
