module
public import LocalPerfectoid.Questions.Q25.TwentyFiveNormal

/-!
# A componentwise function-field test for reducible special fibres

After passage to a return iterate the components are fixed. The tuple
of rational roots need not be regular across intersections. We treat
this issue inside the integral closure in the whole product at once.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Components
open Module TauCeti.Huber TauCeti.Perfectoid

section Height
variable {D S : Type*} [CommRing D] [CommRing S] [Algebra D S]
    (p : ℕ) [hp : Fact p.Prime] [CharP S p]
local notation "inclD" => algebraMap D S

/-- A bound which works simultaneously across the components. -/
theorem uniform_height [IsNoetherian D (integralClosure D S)] :
    ∃ e : ℕ, ∀ z : S, ∀ m : ℕ, (∃ x, inclD x = z ^ (p ^ m)) → ∃ y, inclD y = z ^ (p ^ e) := by
  let layer (n : ℕ) : Submodule D (integralClosure D S) :=
    { carrier := {x | ∃ y : D, inclD y = (x : S) ^ (p ^ n)}
      zero_mem' := ⟨0, by
        rw [map_zero, ZeroMemClass.coe_zero, zero_pow (pow_ne_zero n hp.out.ne_zero)]⟩
      add_mem' := by
        rintro a b ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨x + y, by rw [map_add, hx, hy, Subalgebra.coe_add, add_pow_expChar_pow]⟩
      smul_mem' := by
        rintro c b ⟨y, hy⟩
        refine ⟨c ^ (p ^ n) * y, ?_⟩
        change inclD _ = (c • (b : S)) ^ (p ^ n)
        rw [Algebra.smul_def, mul_pow, map_mul, map_pow, hy] }
  have up (m : ℕ) : layer m ≤ layer (m + 1) := by
    rintro z ⟨x, hx⟩
    exact ⟨x ^ p, by rw [map_pow, hx, ← pow_mul, pow_succ]⟩
  let U : ℕ →o Submodule D (integralClosure D S) := ⟨layer, monotone_nat_of_le_succ up⟩
  obtain ⟨e, he⟩ := monotone_stabilizes_iff_noetherian.mpr (by infer_instance) U
  refine ⟨e, fun z m hz ↦ ?_⟩
  have hInt : IsIntegral D z := by
    obtain ⟨x, hx⟩ := hz
    exact IsIntegral.of_pow (pow_pos hp.out.pos m)
      (show IsIntegral D (z ^ (p ^ m)) by rw [← hx]; exact isIntegral_algebraMap)
  let a : integralClosure D S := ⟨z, hInt⟩
  change a ∈ U e
  rcases le_total m e with hm | hm
  · exact U.monotone hm (show a ∈ U m from hz)
  · rw [he m hm]
    exact hz

end Height

variable {D C : Type*} [CommRing D] (p : ℕ) [Fact p.Prime]
    (L : C → Type*) [∀ i, Field (L i)] [∀ i, CharP (L i) p]
    [Algebra D (∀ i, L i)] (σ : D →+* D)
    (ρ : ∀ i, L i →+* L i)

/-- The maps to the component fields are jointly faithful and
each projected image generates its field by taking fractions. -/
structure GenericPoints : Prop where
  faithful : Function.Injective (algebraMap D (∀ i, L i))
  fractions : ∀ i (x : L i), ∃ a b, (algebraMap D (∀ i, L i)) a i / (algebraMap D (∀ i, L i)) b i =
    x
  compat : ∀ a i, (algebraMap D (∀ i, L i)) (σ a) i = ρ i ((algebraMap D (∀ i, L i)) a i)

variable (U : GenericPoints L σ ρ)

include U in
theorem GenericPoints.iter (n : ℕ) (a : D) (i : C) :
    (algebraMap D (∀ i, L i)) ((σ ^ n) a) i = (ρ i ^ n) ((algebraMap D (∀ i, L i)) a i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ' (ρ i)]
    exact (U.compat _ i).trans (congrArg (ρ i) ih)

variable [CharP (∀ i, L i) p] [IsNoetherian D (integralClosure D (∀ i, L i))]
    {d : ℕ} (hd : ∀ i, ∃ e ≤ d, finrank (frobenius (L i) p).fieldRange (L i) = p ^ e)

include U hd in
/-- One common bound d for the dimensions is enough. For a geometric
tower use the return map as σ, so every component is fixed. -/
theorem criterion :
    Function.Surjective (fun x : Tower σ ↦ x ^ p) ↔
      ∀ i (x : L i), ∃ y, (ρ i ^ d) x = y ^ p := by
  rw [surjective_power_iff]
  constructor
  · intro H i x
    obtain ⟨e, he, hr⟩ := hd i
    have H' (a : D) : ∃ y, (ρ i ^ e) ((algebraMap D (∀ i, L i)) a i) = y ^ p := by
      obtain ⟨n, b, hb⟩ := H a
      exact field_bound p (ρ i) hr ((algebraMap D (∀ i, L i)) a i) n
        ⟨(algebraMap D (∀ i, L i)) b i, by rw [← U.iter, hb, map_pow, Pi.pow_apply]⟩
    obtain ⟨a, b, rfl⟩ := U.fractions i x
    obtain ⟨u, hu⟩ := H' a
    obtain ⟨v, hv⟩ := H' b
    have eq : (ρ i ^ e) ((algebraMap D (∀ i, L i)) a i / (algebraMap D (∀ i, L i)) b i) =
      (u / v) ^ p := by
      rw [map_div₀, hu, hv, div_pow]
    refine ⟨(ρ i ^ (d - e)) (u / v), ?_⟩
    rw [← map_pow, ← eq]
    change _ = ((ρ i ^ (d - e)) * (ρ i ^ e)) _
    rw [← pow_add, Nat.sub_add_cancel he]
  · intro H x
    obtain ⟨e, he⟩ := uniform_height (D := D) (S := ∀ i, L i) p
    have iter (m : ℕ) : ∃ z : ∀ i, L i, (algebraMap D (∀ i, L i)) ((σ ^ (d * m)) x) = z ^
      (p ^ m) := by
      induction m with
      | zero => exact ⟨(algebraMap D (∀ i, L i)) x, by simp⟩
      | succ m ih =>
        obtain ⟨z, hz⟩ := ih
        choose b hb using fun i ↦ H i (z i)
        refine ⟨b, ?_⟩
        rw [Nat.mul_succ, add_comm, pow_add]
        ext i
        change (algebraMap D (∀ i, L i)) ((σ ^ d) ((σ ^ (d * m)) x)) i = _
        rw [U.iter, hz, Pi.pow_apply, map_pow, hb, ← pow_mul, pow_succ', Pi.pow_apply]
    obtain ⟨z, hz⟩ := iter (e + 1)
    obtain ⟨y, hy⟩ := he z (e + 1) ⟨_, hz⟩
    exact ⟨d * (e + 1), y, U.faithful (by rw [hz, map_pow, hy, ← pow_mul, pow_succ])⟩

include U hd in
/-- Analytic criterion for an arbitrary finite-coordinate presentation with
reducible special fibre. The normalization includes all components at once. -/
theorem perfectoid_iff {A B I : Type*} [CommRing A] [UniformSpace A] [IsTopologicalRing A]
    [IsTateRing A] [CommRing B] [UniformSpace B] [IsTopologicalRing B] [IsTateRing B]
    [CompleteSpace B] [T2Space B] [IsUniformAddGroup B] [IsUniform B] [Fintype I]
    {s : powerBoundedSubring A →+* powerBoundedSubring A} {ι : ℕ → A →+* B}
    (P : Presentation s ι) {r : powerBoundedSubring A →+* D} {t : I → powerBoundedSubring A}
    (R : ReductionData p s r σ t) :
    IsPerfectoidTateRing p B ↔ ∀ i (x : L i), ∃ y, (ρ i ^ d) x = y ^ p :=
  (P.perfectoid_iff_reduction p R).trans (criterion p L σ ρ U hd)

include U hd in
/-- The field tests can equally be made on the direct limits of residue
function fields. The proof allows a different depth for each element
at each point. -/
theorem residue_towers :
    Function.Surjective (fun x : Tower σ ↦ x ^ p) ↔
      ∀ i, Function.Surjective (fun x : Tower (ρ i) ↦ x ^ p) := by
  rw [criterion p L σ ρ U hd]
  constructor
  · intro h i
    rw [surjective_power_iff]
    exact fun x ↦ ⟨d, h i x⟩
  · intro h i x
    obtain ⟨e, he, hr⟩ := hd i
    obtain ⟨n, hn⟩ := (surjective_power_iff (ρ i) p).mp (h i) x
    obtain ⟨y, hy⟩ := field_bound p (ρ i) hr x n hn
    refine ⟨(ρ i ^ (d - e)) y, ?_⟩
    rw [← map_pow, ← hy]
    change _ = ((ρ i ^ (d - e)) * (ρ i ^ e)) _
    rw [← pow_add, Nat.sub_add_cancel he]

end ScottishTwentyFive.Components
