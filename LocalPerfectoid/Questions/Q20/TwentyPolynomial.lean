module
public import LocalPerfectoid.Questions.Q20.TwentySplit
public import LocalPerfectoid.Questions.Q20.TwentyMain
import Mathlib.Tactic.Ring

/-!
# Problem 20 for elementwise split equations

A different split polynomial is allowed for each integral element. The
extension does not need a simultaneous embedding into any power of A.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Split
open TauCeti.Huber TauCeti.Perfectoid Collision
variable {A B ι : Type} [CommRing A] [CommRing B] [Algebra A B]
variable (b : B) (x : ι → A)

def Represents (y : ι → A) (a : B) :=
  ∀ (q : Ideal B), q.IsPrime → ∀ i, Ideal.Quotient.mk q b =
    Ideal.Quotient.mk q (algebraMap A B (x i)) →
    Ideal.Quotient.mk q a = Ideal.Quotient.mk q (algebraMap A B (y i))

def graph : Subalgebra A (ι → A) where
  carrier := {y | ∃ a, Represents b x y a}
  zero_mem' := ⟨0, fun _ _ _ _ ↦ by simp⟩
  one_mem' := ⟨1, fun _ _ _ _ ↦ by simp⟩
  algebraMap_mem' a := ⟨algebraMap A B a, fun _ _ _ _ ↦ rfl⟩
  add_mem' := by
    rintro y z ⟨a, ha⟩ ⟨c, hc⟩
    exact ⟨a + c, fun q h i hi ↦ by
      simp only [Pi.add_apply, map_add, ha q h i hi, hc q h i hi]⟩
  mul_mem' := by
    rintro y z ⟨a, ha⟩ ⟨c, hc⟩
    exact ⟨a * c, fun q h i hi ↦ by
      simp only [Pi.mul_apply, map_mul, ha q h i hi, hc q h i hi]⟩

variable [Fintype ι] (h : (∏ i, (b - algebraMap A B (x i))) = 0)
variable (hs : SwanSeminormal B)

include h hs in
theorem unique {y : ι → A} {a c : B} (ha : Represents b x y a) (hc : Represents b x y c) :
    a = c := by
  have := reduced_of_swan hs
  apply sub_eq_zero.mp
  change a - c ∈ (⊥ : Ideal B)
  apply Ideal.isRadical_bot
  rw [Ideal.radical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  rintro q ⟨_, hq⟩
  have hm : (∏ i, (b - algebraMap A B (x i))) ∈ q := by rw [h]; exact q.zero_mem
  obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp hm
  have he := Ideal.Quotient.eq.mpr hi
  exact Ideal.Quotient.eq.mp ((ha q hq i he).trans (hc q hq i he).symm)

include h hs in
theorem graph_square : SquareCube (graph b x) := by
  rintro y ⟨a, ha⟩ ⟨c, hc⟩
  have he : a ^ 3 = c ^ 2 := by
    apply unique b x h hs (y := y ^ 6)
    · intro q hq i hi
      simp only [map_pow, ha q hq i hi, Pi.pow_apply, ← pow_mul]
    · intro q hq i hi
      simp only [map_pow, hc q hq i hi, Pi.pow_apply, ← pow_mul]
  obtain ⟨z, hz, hz'⟩ := hs a c he
  refine ⟨z, fun q hq i hi ↦ ?_⟩
  have h₂ := ha q hq i hi
  have h₃ := hc q hq i hi
  rw [← hz, Pi.pow_apply, map_pow, map_pow, map_pow] at h₂
  rw [← hz', Pi.pow_apply, map_pow, map_pow, map_pow] at h₃
  let u := Ideal.Quotient.mk q z
  let v := Ideal.Quotient.mk q (algebraMap A B (y i))
  change u ^ 2 = v ^ 2 at h₂
  change u ^ 3 = v ^ 3 at h₃
  apply sub_eq_zero.mp
  apply IsReduced.eq_zero
  refine ⟨3, ?_⟩
  change (u - v) ^ 3 = 0
  calc
    _ = 4 * (u ^ 3 - v ^ 3) - 3 * (u + v) * (u ^ 2 - v ^ 2) := by ring
    _ = 0 := by rw [h₂, h₃]; ring

def value (y : graph b x) : B := Classical.choose (show ∃ a, Represents b x y.val a from y.property)

omit [Fintype ι] in
theorem value_spec (y : graph b x) : Represents b x y.val (value b x y) :=
  Classical.choose_spec (show ∃ a, Represents b x y.val a from y.property)

def eval (h : (∏ i, (b - algebraMap A B (x i))) = 0) (hs : SwanSeminormal B) :
    graph b x →ₐ[A] B where
  toFun := value b x
  map_one' := unique b x h hs (value_spec b x 1) (fun _ _ _ _ ↦ by simp)
  map_zero' := unique b x h hs (value_spec b x 0) (fun _ _ _ _ ↦ by simp)
  commutes' a := unique b x h hs (value_spec b x _) (fun _ _ _ _ ↦ rfl)
  map_mul' y z := by
    apply unique b x h hs (value_spec b x _)
    intro q hq i hi
    change _ = Ideal.Quotient.mk q (algebraMap A B (y.val i * z.val i))
    simp only [map_mul, value_spec b x y q hq i hi, value_spec b x z q hq i hi]
  map_add' y z := by
    apply unique b x h hs (value_spec b x _)
    intro q hq i hi
    change _ = Ideal.Quotient.mk q (algebraMap A B (y.val i + z.val i))
    simp only [map_add, value_spec b x y q hq i hi, value_spec b x z q hq i hi]

end ScottishTwenty.Split

namespace ScottishTwenty.Split
open TauCeti.Huber TauCeti.Perfectoid Collision Filter Topology
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    {p : ℕ} [hp : Fact p.Prime]

theorem change_precision {u v : A} (hd : v ∣ (p : A))
    (hu : ∀ x : A, ∃ y, u ^ p ∣ x - y ^ p) (n : ℕ) (hn : v ∣ (u ^ p) ^ n) :
    ∀ x : A, ∃ y, v ∣ x - y ^ p := by
  suffices h : ∀ x : A, ∃ y a : A, v ∣ x - y ^ p - (u ^ p) ^ n * a by
    intro x
    obtain ⟨y, a, ha⟩ := h x
    exact ⟨y, by simpa only [sub_add_cancel] using dvd_add ha (hn.mul_right a)⟩
  clear hn
  induction n with
  | zero =>
    intro x
    exact ⟨0, x, by simp [hp.out.ne_zero]⟩
  | succ n ih =>
    intro x
    obtain ⟨y, z, hz⟩ := hu x
    obtain ⟨w, a, ha⟩ := ih z
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out y (u * w)
    refine ⟨y + u * w, a, ?_⟩
    rw [hr, pow_succ', mul_pow]
    convert dvd_sub (ha.mul_left (u ^ p)) (((hd.mul_right y).mul_right (u * w)).mul_right r) using 1
    rw [← sub_sub, ← sub_sub, hz]
    ring

variable [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]

theorem uniform_precision {ι : Type} [Fintype ι] (C : Subalgebra A (ι → A))
    (ha : AlgebraicApproximation p (powerBoundedSubring A)) (hs : SquareCube C)
    (v : powerBoundedSubring A) (hv : IsPseudoUniformizer (v : A))
    (hd : v ^ p ∣ (p : powerBoundedSubring A)) :
    ∀ x : plus A C, ∃ y, parameter C v ^ p ∣ x - y ^ p := by
  obtain ⟨u, hu, _, hu'⟩ := surjective_mod C ha hs
  obtain ⟨n, hn⟩ : ∃ n : ℕ, v ^ p ∣ (u ^ p) ^ n := by
    have hunit := hv.isUnit.pow p
    have ht := (hu.isTopologicallyNilpotent.pow hp.out.ne_zero)
    have ht' : Tendsto (fun n : ℕ ↦ (↑hunit.unit⁻¹ : A) * ((u : A) ^ p) ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (↑hunit.unit⁻¹ : A))).mul ht
    obtain ⟨n, h⟩ := (ht'.eventually ((isOpen_powerBoundedSubring A).mem_nhds
      (powerBoundedSubring A).zero_mem)).exists
    refine ⟨n, ⟨_, h⟩, Subtype.ext ?_⟩
    change ((u : A) ^ p) ^ n = (v : A) ^ p * ((↑hunit.unit⁻¹ : A) * ((u : A) ^ p) ^ n)
    rw [← mul_assoc, hunit.mul_val_inv, one_mul]
  apply change_precision (u := parameter C u) _ hu' n
  · simpa only [map_pow, parameter] using map_dvd (algebraMap _ (plus A C)) hn
  · simpa only [map_pow, map_natCast, parameter] using map_dvd (algebraMap _ (plus A C)) hd

variable [Algebra.IsIntegral A B]

/-- It suffices that each integral element satisfies a split equation,
even if the list of roots and the degree depend on that element. -/
theorem perfectoid_of_split_equations
    (ha : AlgebraicApproximation p (powerBoundedSubring A)) (hs : SwanSeminormal B)
    (split : ∀ b : plus A B, ∃ (n : ℕ) (x : Fin n → powerBoundedSubring A),
      (∏ i, (b.val - algebraMap A B (x i : A))) = 0)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw := by
  obtain ⟨v, hv, hd, _, _⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (R := A) (p := p)
  apply completion_of_surjective B w hw v hv hd
  intro b
  obtain ⟨n, X, h⟩ := split b
  let x := fun i ↦ (X i : A)
  let C := graph b.val x
  let c : C := ⟨x, b.val, fun _ _ _ hi ↦ hi⟩
  let z : plus A C := ⟨c, (mem_plus C c).mpr (fun i ↦ (X i).property)⟩
  obtain ⟨y, a, ha'⟩ := uniform_precision C ha (graph_square _ _ h hs) v hv hd z
  let f : C →ₐ[A] B := eval b.val x h hs
  have he : f c = b.val := unique b.val x h hs (value_spec b.val x c) (fun _ _ _ hi ↦ hi)
  let lift := fun t : plus A C ↦ (⟨f t.val, (mem_integralClosure_iff _ _).mpr
    (IsIntegral.map f (show IsIntegral (powerBoundedSubring A) t.val from t.property))⟩ : plus A B)
  refine ⟨lift y, lift a, Subtype.ext ?_⟩
  have hh := congrArg (fun t : plus A C ↦ f t.val) ha'
  change f (c - y.val ^ p) = f ((algebraMap A C (v : A)) ^ p * a.val) at hh
  rw [map_sub, map_pow, he, map_mul, map_pow, AlgHom.commutes] at hh
  exact hh

/-- Principal pairs on the base and a split equation for each integral element
suffice in either characteristic. -/
theorem perfectoid_split_principal
    (ha : ∀ f : powerBoundedSubring A, (Ideal.span {f, (p : powerBoundedSubring A)}).IsPrincipal)
    (hs : SwanSeminormal B)
    (split : ∀ b : plus A B, ∃ (n : ℕ) (x : Fin n → powerBoundedSubring A),
      (∏ i, (b.val - algebraMap A B (x i : A))) = 0)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw :=
  perfectoid_of_split_equations (approximation_of_principal_pairs hp.out.ne_zero ha) hs split w hw

end ScottishTwenty.Split
