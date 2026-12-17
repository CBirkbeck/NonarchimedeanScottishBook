module
public import LocalPerfectoid.Questions.Q20.FixedAny

/-! # Frobenius lifting from deep roots at fixed elements alone -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Finset

variable {p : ℕ} [hp : Fact p.Prime]

/-- Multiplying congruences along a p-group orbit gives a norm,
at the cost of lowering the precision by the order of the group. -/
private theorem norm_dvd {R : Type} [CommRing R] {x u : R}
    {ι : Type} [Fintype ι] (k : ℕ) (h : Fintype.card ι = p ^ k)
    (hu : u ∣ (p : R)) (y : ι → R)
    (hy : ∀ i, u ∣ x - y i ^ (p ^ (k + 1))) :
    u ∣ (x - (∏ i, y i) ^ p) ^ (p ^ k) := by
  have hd : u ∣ x ^ (p ^ k) - ((∏ i, y i) ^ p) ^ (p ^ k) := by
    have e : ∏ _i : ι, x = x ^ (p ^ k) := by rw [prod_const, card_univ, h]
    let I : Ideal R := Ideal.span {u}
    have he (i) : Ideal.Quotient.mk I x = Ideal.Quotient.mk I (y i ^ (p ^ (k + 1))) :=
      Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hy i))
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq.mp
    rw [← e, ← pow_mul, ← pow_succ', ← Finset.prod_pow, map_prod, map_prod]
    exact prod_congr rfl (fun i _ ↦ he i)
  obtain ⟨r, hr⟩ := (Commute.all (x - (∏ i, y i) ^ p)
    ((∏ i, y i) ^ p)).exists_add_pow_prime_pow_eq hp.out k
  rw [sub_add_cancel] at hr
  rw [hr, add_right_comm, add_sub_cancel_right, mul_assoc, mul_assoc,
    dvd_add_left (hu.trans (dvd_mul_right _ _))] at hd
  exact hd

variable {A B : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A]
    [IsTateRing A] [CommRing B] [Algebra A B]
    (H : Type) [Group H] [MulSemiringAction H B] [SMulCommClass H A B]

local notation "S" => powerBoundedSubring A
local notation "T" => plus A B
local notation "C" => FixedPoints.subalgebra A B H

/-- Restricting the inclusion of the fixed algebra to integral elements. -/
def plusMap : plus A C →ₐ[S] T :=
  ((((C).val).restrictScalars (S)).comp (plus A C).val).codRestrict (T) fun x ↦
    IsIntegral.map ((C).val.restrictScalars (S))
      (show IsIntegral (S) x.val from x.property)

theorem plusMap_mem (y : T) (hy : ∀ g : H, g • y.val = y.val) :
    ∃ z : plus A C, plusMap (A := A) (B := B) H z = y := by
  let x : C := ⟨y.val, hy⟩
  have hx : IsIntegral (S) x := by
    let f := (C).val.restrictScalars (S)
    have hi : Injective f.toRingHom := Subtype.val_injective
    apply RingHom.IsIntegralElem.of_map hi
    rw [show f.toRingHom.comp (algebraMap (S) C) = algebraMap (S) B from
      RingHom.ext f.commutes]
    exact y.property
  exact ⟨⟨x, hx⟩, rfl⟩

theorem plusMap_dvd (w : S) (hw : IsUnit (w : A)) (x : plus A C)
    (h : parameter B w ∣ plusMap (A := A) (B := B) H x) : parameter C w ∣ x := by
  obtain ⟨y, hy⟩ := h
  have he : x.val.val = algebraMap A B (w : A) * y.val := congrArg Subtype.val hy
  have hfix (g : H) : g • y.val = y.val := by
    apply (hw.map (algebraMap A B)).mul_right_inj.mp
    have hg : g • x.val.val = x.val.val := x.val.property g
    rwa [he, smul_mul', smul_algebraMap] at hg
  obtain ⟨z, hz⟩ := plusMap_mem H y hfix
  refine ⟨z, ?_⟩
  apply (show Injective (plusMap (A := A) (B := B) H) from fun _ _ he ↦
    Subtype.ext (Subtype.ext (congrArg (T).val he)))
  rw [map_mul, hz, hy]
  rfl

variable [Fintype H]

theorem norm_mem (y : T) : ∃ z : plus A C, plusMap (A := A) (B := B) H z =
    ∏ g : H, Tame.action (MulSemiringAction.toAlgHom A B g) y := by
  apply plusMap_mem
  intro g
  let v (i : H) := Tame.action (MulSemiringAction.toAlgHom A B i) y
  change MulSemiringAction.toRingHom H B g ((T).val (∏ i, v i)) = (T).val (∏ i, v i)
  rw [map_prod, map_prod]
  change ∏ i : H, g • i • y.val = ∏ i : H, i • y.val
  simp only [← mul_smul]
  exact Equiv.prod_comp (Equiv.mulLeft g) (fun i : H ↦ i • y.val)

/-- One fixed element needs just one deep root in the whole lattice.
Taking its norm produces a root in the fixed lattice at a still
positive precision. -/
theorem fixed_norm_root (k : ℕ) (hk : Fintype.card H = p ^ k)
    (v : PseudoUniformizerRoots p A)
    (x : plus A C) (y : T) (hy : parameter B (v.rootPB 0) ^ p ∣ plusMap (A := A) (B := B) H x - y ^
      (p ^ (k + 1))) :
    ∃ z : plus A C, parameter C (v.rootPB k) ^ p ∣ x - z ^ p := by
  obtain ⟨z, hz⟩ := norm_mem H y
  let f (g : H) := Tame.action (MulSemiringAction.toAlgHom A B g)
  let u := v.rootPB k
  have hu : IsUnit (u : A) := by
    unfold u
    rw [v.coe_rootPB]
    exact (v.isPseudoUniformizer_root k).isUnit
  have hu' : IsUnit ((u ^ p : S) : A) := by rw [Subring.coe_pow]; exact hu.pow p
  refine ⟨z, ?_⟩
  rw [parameter, ← map_pow]
  apply plusMap_dvd H (u ^ p) hu'
  have hr : IsUnit (algebraMap (T) B (parameter B (u ^ p))) := hu'.map (algebraMap A B)
  apply (IsIntegrallyClosedIn.pow_dvd_pow_iff (pow_ne_zero k hp.out.ne_zero) hr).mp
  have hv : u ^ (p ^ k) = v.rootPB 0 := v.rootPB_pow k
  rw [parameter, ← map_pow, pow_right_comm, hv, map_pow, map_sub, map_pow, hz]
  have hd : parameter B (v.rootPB 0) ^ p ∣ (p : T) := by
    simpa only [parameter, map_natCast, map_pow] using
      map_dvd (algebraMap (S) (T)) (v.rootPB_pow_dvd 0)
  apply norm_dvd k hk hd (fun g ↦ f g y)
  intro g
  have he : f g (plusMap (A := A) (B := B) H x) = plusMap (A := A) (B := B) H x := Subtype.ext
    (x.val.property g)
  have hd' := map_dvd (f g) hy
  rw [map_sub, map_pow, he, map_pow, parameter, AlgHom.commutes] at hd'
  exact hd'

end ScottishTwenty.Solvable
end
