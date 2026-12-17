module

public import LocalPerfectoid.Questions.Q20.FibrePrecision

/-! # The exact fixed-point ideal test modulo p and any parameter -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Separation

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Kummer

/-- The fixed-point ideals on the fibre modulo p and w are generated
by p-th powers of differences. -/
def FibreTest (p : ℕ) (G : Type) {A : Type} [CommRing A] [UniformSpace A]
    [IsTopologicalRing A] [IsTateRing A] (w : powerBoundedSubring A)
    (B : Type) [CommRing B] [Algebra A B] [Group G] [MulSemiringAction G B]
    [SMulCommClass G A B] : Prop :=
  ∀ g : G, let u := fun x : plus A B ↦ x - Tame.action (MulSemiringAction.toAlgHom A B g) x
           Ideal.span (Set.range u) ≤ Ideal.span (insert (p : plus A B)
             (insert (parameter B w) (Set.range fun x ↦ u x ^ p)))

variable {A B G : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [Group G] [Fintype G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

local notation "S" => powerBoundedSubring A
local notation "T" => plus A B

local notation "j" => algebraMap (powerBoundedSubring A) (plus A B)

omit [Fintype G] [Algebra.IsInvariant A B G] in
theorem fibre_of_perfectoid (w : S) (hw : IsPseudoUniformizer (w : A))
    (H : PerfectoidCompletion B w p hw) : FibreTest p G w B := by
  obtain ⟨v, hv, hd, _⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (p := p) (R := A)
  have hr := (completion_iff_roots w hw v hv hd).mp H
  obtain ⟨n, hn⟩ := power_dvd v w hv hw
  have hn' : parameter B w ∣ (parameter B v ^ p) ^ n := by
    rw [pow_right_comm]
    exact (show j w ∣ (j v) ^ n from by rw [← map_pow]; exact map_dvd _ hn).trans
      (dvd_pow_self _ hp.out.ne_zero)
  intro s
  let g := Tame.action (MulSemiringAction.toAlgHom A B s)
  let J := Ideal.span
    (insert (p : T) (insert (parameter B w) (Set.range fun x : T ↦ (x - g x) ^ p)))
  have hpJ : (p : T) ∈ J := Ideal.subset_span (Set.mem_insert _ _)
  have hwJ : parameter B w ∈ J := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  let K := J ⊓ Ideal.comap g.toRingHom J
  have hpK : (p : T) ∈ K := ⟨hpJ, by change g (p : T) ∈ J; rw [map_natCast]; exact hpJ⟩
  have hwK : parameter B w ∈ K := by
    refine ⟨hwJ, ?_⟩
    change g (j w) ∈ J
    rw [AlgHom.commutes]
    exact hwJ
  apply Ideal.span_le.mpr
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := precision_ideal K hpK (u := parameter B v) hr n (K.mem_of_dvd hn' hwK) x
  have h₁ : x - z ^ p ∈ J := hz.1
  have h₂ : g x - (g z) ^ p ∈ J := by
    have h : g (x - z ^ p) ∈ J := hz.2
    rwa [map_sub, map_pow] at h
  have h₃ : (z - g z) ^ p ∈ J :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨z, rfl⟩))
  obtain ⟨a, ha⟩ := exists_add_pow_prime_eq hp.out (z - g z) (g z)
  rw [sub_add_cancel] at ha
  change x - g x ∈ J
  rw [ha] at h₁
  have h₄ := J.mul_mem_right ((z - g z) * g z * a) hpJ
  convert J.add_mem (J.sub_mem h₁ h₂) (J.add_mem h₃ h₄) using 1
  ring

/-- One fibre detects perfectoidness. There is no condition on the group
order or on p-torsion. -/
theorem perfectoid_iff_fibre (hi : Injective (algebraMap A B))
    (w : S) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw ↔ FibreTest p G w B := by
  refine ⟨fibre_of_perfectoid w hw, fun h ↦ ?_⟩
  obtain ⟨π⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  obtain ⟨n, hn⟩ := root_divisor π w hw
  let D : Wild.Scale p (S) := {
    t := fun i ↦ π.rootPB (n + i)
    roots := fun i ↦ by rw [← Nat.add_assoc, π.rootPB_succ_pow]
    dvd := (dvd_pow_self _ hp.out.ne_zero).trans (π.rootPB_pow_dvd _) }
  have hu : IsUnit (algebraMap (T) B (j (D.t 0))) := by
    change IsUnit (algebraMap A B (π.rootPB (n + 0)).val)
    rw [π.coe_rootPB]
    exact (π.isPseudoUniformizer_root _).isUnit.map _
  let v (s : G) := Tame.action (MulSemiringAction.toAlgHom A B s)
  have hv (s : G) (x : T) : (v s x).val = s • x.val := rfl
  let act : MulSemiringAction G (T) :=
    { smul s z := v s z
      one_smul z := Subtype.ext (one_smul G z.val)
      mul_smul s t z := Subtype.ext (mul_smul s t z.val)
      smul_zero s := map_zero (v s)
      smul_add s := map_add (v s)
      smul_one s := map_one (v s)
      smul_mul s := map_mul (v s) }
  have : Algebra.IsInvariant (S) (T) G := by
    constructor
    intro x hx
    obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G) x.val
      (fun s ↦ (hv s x).symm.trans (congrArg Subtype.val (hx s)))
    have ha' : IsIntegral (S) a := IsIntegral.tower_bot hi (by rw [ha]; exact x.property)
    obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral ha'
    exact ⟨c, Subtype.ext ((congrArg (algebraMap A B) hc).trans ha)⟩
  have : SMulCommClass G (S) (T) := ⟨fun g a z ↦ map_smul (v g) a z⟩
  have hf : SaturatedAt p G (j (D.t 0)) := by
    intro s
    refine (h s).trans (Ideal.span_le.mpr ?_)
    rintro _ (rfl | rfl | hx)
    · exact Ideal.mem_of_dvd _ (Wild.divides D 0) (Ideal.subset_span (Set.mem_insert _ _))
    · exact Ideal.mem_of_dvd _ (map_dvd (j) hn) (Ideal.subset_span (Set.mem_insert _ _))
    exact Ideal.subset_span (Set.mem_insert_of_mem _ hx)
  apply completion_of_surjective B w hw (π.rootPB (n + 1))
    (by rw [π.coe_rootPB]; exact π.isPseudoUniformizer_root _) (π.rootPB_pow_dvd _)
  rw [parameter, ← map_pow, π.rootPB_succ_pow]
  exact Wild.roots_at D hu hf

end ScottishTwenty.Separation
end
