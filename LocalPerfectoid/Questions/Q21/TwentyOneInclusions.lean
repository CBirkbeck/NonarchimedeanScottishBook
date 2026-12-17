module
public import LocalPerfectoid.Questions.Q21.TwentyOneLevels
public import TauCeti.RingTheory.AdjoinRoot.Basic

/-! # Transition maps and the completed pullback tower -/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.Gauss
open TauCeti TauCeti.Huber UniformSpace Polynomial

section Change
variable {R S : Type*} [CommRing R] [CommRing S] (p : ℕ)
    (z : R) (w : S) (f : R →+* S) (h : f z = w)

def change : Ramified p z →+* Ramified p w :=
  AdjoinRoot.map f _ _ (by rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, h])

theorem change_of (r : R) :
    change p z w f h (algebraMap R (Ramified p z) r) =
      algebraMap S (Ramified p w) (f r) := AdjoinRoot.map_of _ _ _ _ _

theorem change_root :
    change p z w f h (parameter p z) = parameter p w := AdjoinRoot.map_root _ _ _ _

theorem continuous_change [UniformSpace R] [UniformSpace S]
    [IsTopologicalRing S] (hf : Continuous f) : Continuous (change p z w f h) := by
  apply IsModuleTopology.continuous_of_ringHom (R := R)
  rw [show (change p z w f h).comp (algebraMap R _) =
    (algebraMap S _).comp f from RingHom.ext (change_of p z w f h)]
  exact (continuous_ramified p w).comp hf

variable [Nontrivial R] [Nontrivial S]

theorem change_basis (i : Fin (p + 1)) :
    change p z w f h (AdjoinRoot.basisXPowSubC (p + 1) z i) =
      AdjoinRoot.basisXPowSubC (p + 1) w i := by
  rw [AdjoinRoot.basisXPowSubC_apply, AdjoinRoot.basisXPowSubC_apply, map_pow]
  exact congrArg (· ^ (i : ℕ)) (change_root p z w f h)

theorem change_coord (a : Ramified p z) (i : Fin (p + 1)) :
    (AdjoinRoot.basisXPowSubC (p + 1) w).repr (change p z w f h a) i =
      f ((AdjoinRoot.basisXPowSubC (p + 1) z).repr a i) := by
  let b := AdjoinRoot.basisXPowSubC (p + 1) z
  let d := AdjoinRoot.basisXPowSubC (p + 1) w
  have he : change p z w f h a = ∑ j, (f (b.repr a j)) • d j := by
    conv_lhs => rw [← b.sum_repr a, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Algebra.smul_def, map_mul, change_of, change_basis, Algebra.smul_def]
  rw [he]
  exact congrFun (d.repr_sum_self (fun j ↦ f (b.repr a j))) i

theorem change_injective (hf : Function.Injective f) : Function.Injective (change p z w f h) := by
  intro a b he
  apply (AdjoinRoot.basisXPowSubC (p + 1) z).repr.injective
  ext i
  apply hf
  rw [← change_coord p z w f h, ← change_coord p z w f h, he]

end Change

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] (p : ℕ) (c : K)
    [hp : Fact p.Prime] [hc : Fact (‖c‖ < 1)]

def incl (i j : ℕ) (h : i ≤ j) : D p c i →+* D p c j :=
  change p _ _ (Subring.inclusion (L_mono p c h)) rfl

def inclA (i : ℕ) : D p c i →+* A p c :=
  change p _ _ (L p c i).subtype rfl

theorem inclA_injective (i : ℕ) : Function.Injective (inclA p c i) :=
  change_injective p _ _ _ _ Subtype.val_injective

theorem inclA_continuous (i : ℕ) : Continuous (inclA p c i) :=
  continuous_change p _ _ _ _ continuous_subtypeVal

theorem incl_continuous (i j : ℕ) (h : i ≤ j) : Continuous (incl p c i j h) :=
  continuous_change p _ _ _ _ (continuous_subtypeVal.subtype_mk _)

theorem incl_compat (i j : ℕ) (h : i ≤ j) :
    (inclA p c j).comp (incl p c i j h) = inclA p c i := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    change inclA p c j (incl p c i j h (algebraMap (L p c i) _ a)) =
      inclA p c i (algebraMap (L p c i) _ a)
    erw [incl, inclA, inclA, change_of, change_of, change_of]
    rfl
  · unfold inclA incl change
    rw [RingHom.comp_apply, AdjoinRoot.map_root, AdjoinRoot.map_root, AdjoinRoot.map_root]

theorem inclA_mono : Monotone fun i ↦ (inclA p c i).range := by
  rintro i j h _ ⟨x, rfl⟩
  exact ⟨incl p c i j h x, DFunLike.congr_fun (incl_compat p c i j h) x⟩

theorem dense_inclA : Dense (⋃ i, Set.range (inclA p c i)) := by
  have hdir := (inclA_mono p c).directed_le
  let U := ⨆ i, (inclA p c i).range
  have he : (U : Set (A p c)) = ⋃ i, Set.range (inclA p c i) :=
    Subring.coe_iSup_of_directed hdir
  rw [← he]
  let g := algebraMap (B p c) (A p c)
  refine (dense_adjoin p (Z p c 0) (scalar p c) (Z p c) (dense_Z p c)).mono ?_
  change Subring.closure _ ≤ U
  apply Subring.closure_le.mpr
  rintro _ (rfl | ⟨a, rfl⟩ | ⟨i, rfl⟩)
  · exact le_iSup (fun i ↦ (inclA p c i).range) 0 ⟨parameter p (first p c 0),
      change_root p _ _ _ _⟩
  · let x : L p c 0 := ⟨scalar p c a, scalar_mem p c 0 a⟩
    exact le_iSup (fun i ↦ (inclA p c i).range) 0
      ⟨algebraMap (L p c 0) _ x, change_of p _ _ _ _ x⟩
  · let x : L p c i := ⟨Z p c i, Z_mem p c i⟩
    exact le_iSup (fun i ↦ (inclA p c i).range) i
      ⟨algebraMap (L p c i) _ x, change_of p _ _ _ _ x⟩

end ScottishTwentyOne.Gauss
