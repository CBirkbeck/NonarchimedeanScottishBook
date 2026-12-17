module

public import LocalPerfectoid.Questions.Q39.Equations
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences

/-!
# Integral cohomology from one reduction

On every denominator level of the algebraic chart complex, insertion gives
an explicit annihilator. For the integral comparison, one reduction modulo
the pseudouniformizer suffices. The proof uses the two long exact sequences
and elementwise torsion, without commuting cohomology with completion.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyNine.Charts

variable {R α : Type*} [CommRing R] (f : α → R) {π : R} {k m n : ℕ}

/-- Insertion preserves the integral arrays because it lowers the required
ideal power. In particular the generators at level m kill its cohomology. -/
theorem weight_annihilates (a : α) (x : Level f k m) : f a ^ m • x = 0 := by
  obtain ⟨z, rfl⟩ := (LinearMap.range (boundaries f m k)).mkQ_surjective x
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have h : insertFirst a z.val ∈ terms f m k := by
    refine ⟨z.property.1.1.insert a, fun t ↦ ?_⟩
    exact Ideal.pow_le_pow_right (Nat.mul_le_mul_right m (Nat.le_succ k))
      (z.property.1.2 (Fin.cons a t))
  refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
  have e := contraction (fun i ↦ f i ^ m) a z.val
  rw [show differential _ _ z.val = 0 from z.property.2, show insertFirst a
      (0 : Cochains R α (k + 2)) = 0 from rfl] at e
  exact (sub_eq_zero.mp e.symm).symm

/-- One explicit exponent annihilates every degree at a fixed denominator
level, over arbitrary commutative rings. -/
theorem level_annihilator [Fintype α] (hπ : π ^ n ∈ ideal f)
    (x : Level f k m) : π ^ (n * max m ((m - 1) * Fintype.card α + 1)) • x = 0 := by
  let N := max m ((m - 1) * Fintype.card α + 1)
  let J := Ideal.span (Set.range fun i ↦ f i ^ m)
  have hx : (π ^ n) ^ N ∈ J := by
    have hi : (π ^ n) ^ N ∈ ideal f ^ N := Ideal.pow_mem_pow hπ N
    rw [ideal, ← diagonal_reduction f (m := m) (le_max_left _ _)
      (Nat.lt_of_succ_le (le_max_right _ _))] at hi
    exact Ideal.mul_le_left hi
  rw [pow_mul]
  change (π ^ n) ^ N • x = 0
  generalize (π ^ n) ^ N = y at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact weight_annihilates f a x
  | zero => exact zero_smul R x
  | add a b _ _ ha hb => rw [add_smul, ha, hb, add_zero]
  | smul a b _ hb => rw [smul_assoc, hb, smul_zero]

/-- Every algebraic chart class is individually killed by a power of π. -/
theorem chart_torsion [Finite α] (hf : Admissible f π) (x : H f k) :
    ∃ N : ℕ, π ^ N • x = 0 := by
  let := Fintype.ofFinite α
  obtain ⟨n, hn⟩ := hf
  obtain ⟨u, rfl⟩ := (comparison_bijective f k).2 x
  obtain ⟨m, z, rfl⟩ := Module.DirectLimit.exists_of u
  refine ⟨n * max m ((m - 1) * Fintype.card α + 1), ?_⟩
  rw [← map_smul, ← map_smul, level_annihilator f hn z, map_zero, map_zero]

theorem ComparisonData.torsion {j : ℕ} {G : Fin j → Type*} [∀ i, AddCommGroup (G i)]
    [∀ i, Module R (G i)] (C : ComparisonData π G) (i : Fin j) (x : G i) :
    ∃ N : ℕ, π ^ N • x = 0 := by
  obtain ⟨ι, hi, hn, g, hg, y, rfl⟩ := C.represents i x
  obtain ⟨N, hN⟩ := chart_torsion g hg y
  exact ⟨N, by rw [← map_smul, hN, map_zero]⟩

end ScottishThirtyNine.Charts

namespace ScottishThirtyNine.Transfer

section SingleDegree

variable {M N U V U' V' : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup U'] [AddCommGroup V']
    {s : M →+ M} {t : N →+ N} {a : M →+ N}
    {b : U →+ V} {c : U' →+ V'}
    {δ : U →+ M} {ε : V →+ N} {r : M →+ U'} {w : N →+ V'}

/-- Lift a class killed by any iterate from two adjacent comparisons modulo
one power. After lifting its multiple, injectivity in the present degree
permits division upstairs. The correction lifts via the preceding degree. -/
theorem surjective (comm : ∀ x, a (s x) = t (a x))
    (red : ∀ x, c (r x) = w (a x)) (conn : ∀ x, a (δ x) = ε (b x))
    (hM : Function.Exact s r) (hN : Function.Exact t w) (hδ : Function.Exact ε t)
    (hb : Function.Surjective b) (hc : Function.Injective c)
    (ht : ∀ y, ∃ n : ℕ, t^[n] y = 0) : Function.Surjective a := by
  intro y
  obtain ⟨n, hn⟩ := ht y
  induction n generalizing y with
  | zero =>
    change y = 0 at hn
    exact ⟨0, (map_zero a).trans hn.symm⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    obtain ⟨x, hx⟩ := ih (t y) hn
    have h : r x = 0 := hc (by rw [red, hx, map_zero]; exact (hN _).mpr ⟨y, rfl⟩)
    obtain ⟨z, rfl⟩ := (hM x).mp h
    have hy : t (y - a z) = 0 := by rw [map_sub, ← comm, hx, sub_self]
    obtain ⟨v, hv⟩ := (hδ _).mp hy
    obtain ⟨u, rfl⟩ := hb v
    exact ⟨δ u + z, by rw [map_add, conn, hv, sub_add_cancel]⟩

variable {M₀ N₀ : Type*} [AddCommGroup M₀] [AddCommGroup N₀]
    {a₀ : M₀ →+ N₀} {r₀ : M₀ →+ U} {w₀ : N₀ →+ V}

/-- For injectivity, the previous integral comparison need only be
surjective, including in degree zero. -/
theorem injective (comm : ∀ x, a (s x) = t (a x))
    (red : ∀ x, b (r₀ x) = w₀ (a₀ x)) (conn : ∀ x, a (δ x) = ε (b x))
    (hM : Function.Exact r₀ δ) (hN : Function.Exact w₀ ε) (hδ : Function.Exact δ s)
    (ha : Function.Surjective a₀) (hb : Function.Injective b)
    (hs : ∀ x, ∃ n : ℕ, s^[n] x = 0) : Function.Injective a := by
  suffices hz : ∀ x, a x = 0 → x = 0 by
    intro x y h
    exact sub_eq_zero.mp (hz (x - y) (by rw [map_sub, h, sub_self]))
  intro x hx
  obtain ⟨n, hn⟩ := hs x
  induction n generalizing x with
  | zero => exact hn
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    have he := ih (s x) (by rw [comm, hx, map_zero]) hn
    obtain ⟨u, rfl⟩ := (hδ x).mp he
    obtain ⟨v, hv⟩ := (hN _).mp ((conn u).symm.trans hx)
    obtain ⟨z, rfl⟩ := ha v
    exact (hM u).mpr ⟨z, hb ((red z).trans hv)⟩

end SingleDegree

section Graded

variable {M N U V : ℕ → Type*}
    [∀ k, AddCommGroup (M k)] [∀ k, AddCommGroup (N k)]
    [∀ k, AddCommGroup (U k)] [∀ k, AddCommGroup (V k)]

/-- The long exact sequence arising from one regular endomorphism of the
coefficient sheaf. This also applies to filtered colimits of such sequences. -/
structure Reduction (M U : ℕ → Type*) [∀ k, AddCommGroup (M k)]
    [∀ k, AddCommGroup (U k)] (s : ∀ k, M k →+ M k) where
  reduce : ∀ k, M k →+ U k
  connect : ∀ k, U k →+ M (k + 1)
  exactReduce : ∀ k, Function.Exact (s k) (reduce k)
  exactConnect : ∀ k, Function.Exact (reduce k) (connect k)
  exactMultiply : ∀ k, Function.Exact (connect k) (s (k + 1))

variable {s : ∀ k, M k →+ M k} {t : ∀ k, N k →+ N k}

/-- Integral transfer for a single modulus. Only degree-zero surjectivity is
required of the integral comparison. No uniform torsion exponent is needed
and only the target needs a torsion hypothesis in lower degrees. -/
theorem integral_range (S : Reduction M U s) (T : Reduction N V t)
    (a : ∀ k, M k →+ N k) (b : ∀ k, U k →+ V k)
    (comm : ∀ k x, a k (s k x) = t k (a k x))
    (red : ∀ k x, b k (S.reduce k x) = T.reduce k (a k x))
    (conn : ∀ k x, a (k + 1) (S.connect k x) = T.connect k (b k x))
    (h₀ : Function.Surjective (a 0)) (k : ℕ)
    (hb : ∀ i ≤ k + 1, Function.Bijective (b i))
    (ht : ∀ i ≤ k, ∀ y, ∃ n : ℕ, (t (i + 1))^[n] y = 0)
    (hs : ∀ x, ∃ n : ℕ, (s (k + 1))^[n] x = 0) : Function.Bijective (a (k + 1)) := by
  have ha : ∀ i ≤ k + 1, Function.Surjective (a i) := by
    rintro (_ | i) hi
    · exact h₀
    exact surjective (comm _) (red _) (conn i) (S.exactReduce _) (T.exactReduce _)
      (T.exactMultiply i) (hb i (by omega)).2 (hb (i + 1) hi).1 (ht i (by omega))
  exact ⟨injective (comm _) (red k) (conn k) (S.exactConnect k) (T.exactConnect k)
    (S.exactMultiply k) (ha k (by omega)) (hb k (by omega)).1 hs, ha _ le_rfl⟩

/-- All positive degrees of the integral comparison. -/
theorem integral (S : Reduction M U s) (T : Reduction N V t)
    (a : ∀ k, M k →+ N k) (b : ∀ k, U k →+ V k)
    (comm : ∀ k x, a k (s k x) = t k (a k x))
    (red : ∀ k x, b k (S.reduce k x) = T.reduce k (a k x))
    (conn : ∀ k x, a (k + 1) (S.connect k x) = T.connect k (b k x))
    (h₀ : Function.Surjective (a 0)) (hb : ∀ k, Function.Bijective (b k))
    (ht : ∀ k y, ∃ n : ℕ, (t (k + 1))^[n] y = 0) (k : ℕ)
    (hs : ∀ x, ∃ n : ℕ, (s (k + 1))^[n] x = 0) : Function.Bijective (a (k + 1)) :=
  integral_range S T a b comm red conn h₀ k (fun i _ ↦ hb i) (fun i _ ↦ ht i) hs

end Graded

section Sheaves

open CategoryTheory CategoryTheory.Sheaf

universe w' w v u
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{w}]
    [HasExt.{w', max u w, max (max u v) (w + 1)} (Sheaf J AddCommGrpCat.{w})]

/-- Mathlib sheaf cohomology supplies the exactness used in integral transfer. -/
def sheaf {F Q : Sheaf J AddCommGrpCat.{w}} (s : F ⟶ F) (r : F ⟶ Q)
    {e : s ≫ r = 0} (h : (ShortComplex.mk s r e).ShortExact) :
    Reduction (H F) (H Q) (H.map s) where
  reduce := H.map r
  connect k := H.δ h k (k + 1) rfl
  exactReduce k := (ShortComplex.ab_exact_iff_function_exact _).mp (H.longSequence_exact₂' h k)
  exactConnect k := (ShortComplex.ab_exact_iff_function_exact _).mp
    (H.longSequence_exact₃' h k (k + 1) rfl)
  exactMultiply k := (ShortComplex.ab_exact_iff_function_exact _).mp
    (H.longSequence_exact₁' h k (k + 1) rfl)

/-- Comparison of two short exact sequences of abelian sheaves on any
site. The induced map on positive integral cohomology is bijective once
the single quotient comparison is bijective and the torsion hypotheses hold. -/
theorem sheaf_integral {F G Q P : Sheaf J AddCommGrpCat.{w}}
    {s : F ⟶ F} {r : F ⟶ Q} {t : G ⟶ G} {w₁ : G ⟶ P}
    {e : s ≫ r = 0} {d : t ≫ w₁ = 0}
    (h : (ShortComplex.mk s r e).ShortExact) (h' : (ShortComplex.mk t w₁ d).ShortExact)
    (a : F ⟶ G) (b : Q ⟶ P) (comm : a ≫ t = s ≫ a) (red : a ≫ w₁ = r ≫ b)
    (h₀ : Function.Surjective (H.map a 0))
    (hb : ∀ k, Function.Bijective (H.map b k))
    (ht : ∀ k y, ∃ n : ℕ, (H.map t (k + 1))^[n] y = 0)
    (hs : ∀ k x, ∃ n : ℕ, (H.map s (k + 1))^[n] x = 0)
    (k : ℕ) : Function.Bijective (H.map a (k + 1)) := by
  let φ : ShortComplex.mk s r e ⟶ ShortComplex.mk t w₁ d :=
    ShortComplex.homMk a a b comm red
  refine integral (sheaf s r h) (sheaf t w₁ h') (H.map a) (H.map b)
    ?_ ?_ ?_ h₀ hb ht k (hs k)
  · intro i x
    rw [← H.map_comp_apply, ← H.map_comp_apply, comm]
  · intro i x
    change H.map b i (H.map r i x) = H.map w₁ i (H.map a i x)
    rw [← H.map_comp_apply, ← H.map_comp_apply, red]
  · exact fun i x ↦ (H.δ_naturality i (i + 1) rfl h h' φ x).symm

end Sheaves

section Filtered

open AddCommGroup.DirectLimit

variable {ι : Type*} [Preorder ι] [DecidableEq ι] [Nonempty ι] [IsDirectedOrder ι]

/-- Exactness at a term of the directed colimit, for additive groups. -/
theorem exact_colimit {X Y Z : ι → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
    {F : ∀ i j : ι, i ≤ j → X i →+ X j}
    {G : ∀ i j : ι, i ≤ j → Y i →+ Y j}
    {K : ∀ i j : ι, i ≤ j → Z i →+ Z j}
    [DirectedSystem Z (K · · ·)]
    (a : ∀ i, X i →+ Y i) (b : ∀ i, Y i →+ Z i)
    (ha : ∀ i j e, (a j).comp (F i j e) = (G i j e).comp (a i))
    (hb : ∀ i j e, (b j).comp (G i j e) = (K i j e).comp (b i))
    (he : ∀ i, Function.Exact (a i) (b i)) :
    Function.Exact (map a ha) (map b hb) := by
  intro y
  constructor
  · induction y using AddCommGroup.DirectLimit.induction_on with
    | ih i y =>
      rw [map_apply_of]
      intro hy
      obtain ⟨j, e, hj⟩ := of.zero_exact i _ hy
      have hz : b j (G i j e y) = 0 := (DFunLike.congr_fun (hb i j e) y).trans hj
      obtain ⟨x, hx⟩ := (he j _).mp hz
      exact ⟨of X F j x, by rw [map_apply_of, hx, of_f]⟩
  · rintro ⟨x, rfl⟩
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih i x => rw [map_apply_of, map_apply_of, (he i).apply_apply_eq_zero, map_zero]

/-- Apply exactness to all three positions in the reduction long exact
sequences of a directed system. The maps may come from different sites. -/
def Reduction.directLimit {M U : ℕ → ι → Type*}
    [∀ k i, AddCommGroup (M k i)] [∀ k i, AddCommGroup (U k i)]
    (F : ∀ k, ∀ i j : ι, i ≤ j → M k i →+ M k j)
    (G : ∀ k, ∀ i j : ι, i ≤ j → U k i →+ U k j)
    [∀ k, DirectedSystem (M k) (F k · · ·)] [∀ k, DirectedSystem (U k) (G k · · ·)]
    {s : ∀ k i, M k i →+ M k i}
    (S : ∀ i, Reduction (fun k ↦ M k i) (fun k ↦ U k i) (fun k ↦ s k i))
    (hs : ∀ k i j e, (s k j).comp (F k i j e) = (F k i j e).comp (s k i))
    (hr : ∀ k i j e, ((S j).reduce k).comp (F k i j e) =
      (G k i j e).comp ((S i).reduce k))
    (hc : ∀ k i j e, ((S j).connect k).comp (G k i j e) =
      (F (k + 1) i j e).comp ((S i).connect k)) :
    Reduction (fun k ↦ AddCommGroup.DirectLimit (M k) (F k))
      (fun k ↦ AddCommGroup.DirectLimit (U k) (G k)) (fun k ↦ map (s k) (hs k)) where
  reduce k := map (fun i ↦ (S i).reduce k) (hr k)
  connect k := map (fun i ↦ (S i).connect k) (hc k)
  exactReduce k := exact_colimit _ _ (hs k) (hr k) fun i ↦ (S i).exactReduce k
  exactConnect k := exact_colimit _ _ (hr k) (hc k) fun i ↦ (S i).exactConnect k
  exactMultiply k := exact_colimit _ _ (hc k) (hs (k + 1)) fun i ↦ (S i).exactMultiply k

end Filtered

section System

open AddCommGroup.DirectLimit
variable {ι : Type*} [Preorder ι] [DecidableEq ι] [Nonempty ι] [IsDirectedOrder ι]

private theorem onto_lift {X : ι → Type*} [∀ i, AddCommGroup (X i)]
    {Y : Type*} [AddCommGroup Y] {F : ∀ i j : ι, i ≤ j → X i →+ X j}
    {a : ∀ i, X i →+ Y} (ha : ∀ i j e x, a j (F i j e x) = a i x) :
    Function.Surjective (lift X F Y a ha) ↔ ∀ y, ∃ i x, a i x = y := by
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := h y
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih i x => exact ⟨i, x, (lift_of ..).symm⟩
  · intro h y
    obtain ⟨i, x, e⟩ := h y
    exact ⟨of X F i x, by rw [lift_of, e]⟩

private theorem inj_lift {X : ι → Type*} [∀ i, AddCommGroup (X i)]
    {Y : Type*} [AddCommGroup Y] {F : ∀ i j : ι, i ≤ j → X i →+ X j}
    [DirectedSystem X (F · · ·)]
    {a : ∀ i, X i →+ Y} (ha : ∀ i j e x, a j (F i j e x) = a i x) :
    Function.Injective (lift X F Y a ha) ↔ ∀ i x, a i x = 0 ↔ ∃ j e, F i j e x = 0 := by
  let L := lift X F Y a ha
  constructor
  · intro h i x
    constructor
    · intro hx
      exact of.zero_exact i x (h (by rw [lift_of, hx, map_zero]))
    · rintro ⟨j, e, he⟩
      rw [← ha i j e, he, map_zero]
  · intro h x y he
    apply sub_eq_zero.mp
    have hxy : L (x - y) = 0 := by rw [map_sub, show L x = L y from he, sub_self]
    generalize x - y = z at hxy ⊢
    induction z using AddCommGroup.DirectLimit.induction_on with
    | ih i z =>
      obtain ⟨j, e, he⟩ := (h i z).mp ((lift_of ..).symm.trans hxy)
      rw [← of_f e, he, map_zero]

/-- Stagewise form of integral transfer. The hypotheses on the reduced
comparison only ask for representatives and eventual vanishing, and the
same properties follow integrally in positive degree. -/
theorem integral_stages {M U : ℕ → ι → Type*} {N V : ℕ → Type*}
    [∀ k i, AddCommGroup (M k i)] [∀ k i, AddCommGroup (U k i)]
    [∀ k, AddCommGroup (N k)] [∀ k, AddCommGroup (V k)]
    (F : ∀ k, ∀ i j : ι, i ≤ j → M k i →+ M k j)
    (G : ∀ k, ∀ i j : ι, i ≤ j → U k i →+ U k j)
    [∀ k, DirectedSystem (M k) (F k · · ·)] [∀ k, DirectedSystem (U k) (G k · · ·)]
    {s : ∀ k i, M k i →+ M k i} {t : ∀ k, N k →+ N k}
    (S : ∀ i, Reduction (fun k ↦ M k i) (fun k ↦ U k i) (fun k ↦ s k i))
    (T : Reduction N V t)
    (hs : ∀ k i j e, (s k j).comp (F k i j e) = (F k i j e).comp (s k i))
    (hr : ∀ k i j e, ((S j).reduce k).comp (F k i j e) =
      (G k i j e).comp ((S i).reduce k))
    (hc : ∀ k i j e, ((S j).connect k).comp (G k i j e) =
      (F (k + 1) i j e).comp ((S i).connect k))
    (a : ∀ k i, M k i →+ N k) (b : ∀ k i, U k i →+ V k)
    (ha : ∀ k i j e x, a k j (F k i j e x) = a k i x)
    (hb : ∀ k i j e x, b k j (G k i j e x) = b k i x)
    (comm : ∀ k i x, a k i (s k i x) = t k (a k i x))
    (red : ∀ k i x, b k i ((S i).reduce k x) = T.reduce k (a k i x))
    (conn : ∀ k i x, a (k + 1) i ((S i).connect k x) = T.connect k (b k i x))
    (h₀ : ∀ y, ∃ i x, a 0 i x = y)
    (reps : ∀ k y, ∃ i x, b k i x = y)
    (detect : ∀ k i x, b k i x = 0 ↔ ∃ j e, G k i j e x = 0)
    (tors : ∀ k i x, ∃ n : ℕ, (s (k + 1) i)^[n] x = 0)
    (tort : ∀ k y, ∃ n : ℕ, (t (k + 1))^[n] y = 0) (k : ℕ) :
    (∀ y, ∃ i x, a (k + 1) i x = y) ∧
      (∀ i x, a (k + 1) i x = 0 ↔ ∃ j e, F (k + 1) i j e x = 0) := by
  rw [← onto_lift (ha (k + 1)), ← inj_lift (ha (k + 1)), and_comm]
  refine integral (Reduction.directLimit F G S hs hr hc) T
    (fun l ↦ lift _ _ _ _ (ha l)) (fun l ↦ lift _ _ _ _ (hb l))
    ?_ ?_ ?_ ((onto_lift (ha 0)).mpr h₀)
    (fun l ↦ ⟨(inj_lift (hb l)).mpr (detect l), (onto_lift (hb l)).mpr (reps l)⟩)
    tort k ?_
  · intro l x
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih i x => rw [map_apply_of, lift_of, lift_of, comm]
  · intro l x
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih i x => simp only [Reduction.directLimit, map_apply_of, lift_of, red]
  · intro l x
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih i x => simp only [Reduction.directLimit, map_apply_of, lift_of, conn]
  · intro x
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih i x =>
      obtain ⟨n, hn⟩ := tors k i x
      have he (m : ℕ) : (map _ (hs (k + 1)))^[m] (of _ (F (k + 1)) i x) =
          of _ (F (k + 1)) i ((s (k + 1) i)^[m] x) := by
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
            map_apply_of]
      exact ⟨n, by rw [he, hn, map_zero]⟩

end System

end ScottishThirtyNine.Transfer

namespace ScottishThirtyNine.Charts

open Transfer

variable {R : Type*} [CommRing R] {π : R} {j : ℕ}
    {M N U V : ℕ → Type*}
    [∀ k, AddCommGroup (M k)] [∀ k, AddCommGroup (N k)]
    [∀ k, Module R (M k)] [∀ k, Module R (N k)]
    [∀ k, AddCommGroup (U k)] [∀ k, AddCommGroup (V k)]

theorem iterate_smulAddHom {X : Type*} [AddCommGroup X] [Module R X] (n : ℕ) (x : X) :
    (smulAddHom R X π)^[n] x = π ^ n • x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ, mul_smul]
    rfl

/-- Transport the two chart comparison properties to positive target
cohomology using only the reduction modulo π. Source torsion is automatic
from the actual affine chart complexes. -/
def ComparisonData.transfer
    (C : ComparisonData π (fun i : Fin j ↦ M (i.val + 1)))
    (S : Reduction M U (fun k ↦ smulAddHom R (M k) π))
    (T : Reduction N V (fun k ↦ smulAddHom R (N k) π))
    (a : ∀ k, M k →ₗ[R] N k) (b : ∀ k, U k →+ V k)
    (red : ∀ k x, b k (S.reduce k x) = T.reduce k (a k x))
    (conn : ∀ k x, a (k + 1) (S.connect k x) = T.connect k (b k x))
    (h₀ : Function.Surjective (a 0)) (hb : ∀ k ≤ j, Function.Bijective (b k))
    (ht : ∀ k < j, ∀ y : N (k + 1), ∃ n : ℕ, π ^ n • y = 0) :
    ComparisonData π (fun i : Fin j ↦ N (i.val + 1)) := by
  have ha (i : Fin j) : Function.Bijective (a (i.val + 1)) := by
    refine Transfer.integral_range S T (fun k ↦ (a k).toAddMonoidHom) b
      (fun k x ↦ map_smul (a k) π x) red conn h₀ i.val
      (fun k hk ↦ hb k (by omega)) ?_ ?_
    · intro k hk y
      simpa only [iterate_smulAddHom] using ht k (by omega) y
    · intro x
      simpa only [iterate_smulAddHom] using C.torsion i x
  refine ⟨fun g hg i ↦ (a (i.val + 1)).comp (C.toGroup g hg i), ?_, ?_⟩
  · intro i y
    obtain ⟨x, rfl⟩ := (ha i).2 y
    obtain ⟨ι, hι, hn, g, hg, z, rfl⟩ := C.represents i x
    exact ⟨ι, hι, hn, g, hg, z, rfl⟩
  · intro ι _ _ g hg i x
    rw [LinearMap.comp_apply, ← C.detects g hg i x]
    exact ⟨fun h ↦ (ha i).1 (h.trans (map_zero _).symm), fun h ↦ by rw [h, map_zero]⟩

/-- The finite-equations criterion after comparison modulo π in degrees
zero through j. -/
theorem bounded_iff_of_reduction [TauCeti.IsCoherentRing R]
    (C : ComparisonData π (fun i : Fin j ↦ M (i.val + 1)))
    (S : Reduction M U (fun k ↦ smulAddHom R (M k) π))
    (T : Reduction N V (fun k ↦ smulAddHom R (N k) π))
    (a : ∀ k, M k →ₗ[R] N k) (b : ∀ k, U k →+ V k)
    (red : ∀ k x, b k (S.reduce k x) = T.reduce k (a k x))
    (conn : ∀ k x, a (k + 1) (S.connect k x) = T.connect k (b k x))
    (h₀ : Function.Surjective (a 0)) (hb : ∀ k ≤ j, Function.Bijective (b k))
    (ht : ∀ k < j, ∀ y : N (k + 1), ∃ n : ℕ, π ^ n • y = 0) :
    (∀ i : Fin j, ∃ n : ℕ, ∀ y : N (i.val + 1), π ^ n • y = 0) ↔
      ∃ n : ℕ, Equations π (π ^ n) j :=
  bounded_iff π _ (C.transfer S T a b red conn h₀ hb ht)

end ScottishThirtyNine.Charts
end
