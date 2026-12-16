module
public import LocalPerfectoid.Questions.Q20.CriticalDetect

/-! # Descent of integral Frobenius lifts along the critical model -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical.Data
open Polynomial Function TensorProduct
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000
variable {S A B ι : Type} [CommRing S] [CommRing A] [Algebra S A]
    [CommRing B] [Algebra A B] [Fintype ι] (D : Data S ι)
local notation "L" => A ⊗[S] D.Model
local notation "F" => D.F.map (algebraMap S A)
local notation "C₀" => AdjoinRoot (D.F.map (algebraMap S A))
local notation "r" => AdjoinRoot.root (D.F.map (algebraMap S A))
local notation "j" => (Algebra.TensorProduct.includeRight : D.Model →ₐ[S] (L))

variable {e : AdjoinRoot (D.F.map (algebraMap S A)) →ₐ[A] B} (he : Subintegral e.toRingHom)
    (f : B →ₐ[A] (A ⊗[S] D.Model))
    (hf : f (e (AdjoinRoot.root _)) = Algebra.TensorProduct.includeRight D.x)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Algebra S B] [IsScalarTower S A B] [IsIntegrallyClosedIn S A]

omit [IsIntegrallyClosedIn S A] [IsScalarTower S A B] in
private lemma push {T : Type} [CommRing T] [Algebra S T]
    (k : B →ₐ[S] T) {x : B} (h : IsIntegral S x) : IsIntegral S (k x) :=
  h.map k

omit [IsIntegrallyClosedIn S A] [IsScalarTower S A B] in
private lemma reflect {T M : Type} [CommRing M] [CommRing T] [Algebra S M] [Algebra S T]
    [Algebra.IsIntegral S M] (k : B →ₐ[S] T) (j' : M →ₐ[S] T) (hi : Injective k)
    {b : B} {u : M} (h : k b = j' u) : IsIntegral S b :=
  (isIntegral_algHom_iff k hi).mp (h.symm ▸ (Algebra.IsIntegral.isIntegral u).map j')

omit [IsIntegrallyClosedIn S A] [IsScalarTower S A B] in
private lemma identity {T M : Type} [CommRing M] [CommRing T] [Algebra S M] [Algebra S T]
    (k : B →ₐ[S] T) (j' : M →ₐ[S] T) (hi : Injective k)
    {b y z : B} {b' y' z' : M} {w : S} {p : ℕ}
    (hb : k b = j' b') (hy : k y = j' y') (hz : k z = j' z')
    (he : b' - y'^p = algebraMap S M w * z') :
    b - y^p = algebraMap S B w * z := by
  apply hi
  rw [map_sub,map_mul,map_pow,hb,hy,hz,k.commutes,←map_pow,←map_sub,he,map_mul,j'.commutes]

lemma integral_preimage {b : B} (hb : IsIntegral S b) :
    ∃ x : D.Model, f b = j x := by
  let τ := Algebra.TensorProduct.comm S A D.Model
  let k : B →ₐ[S] (D.Model ⊗[S] A) := τ.toAlgHom.comp (f.restrictScalars S)
  have hh : IsIntegral S (k b) := push (T := D.Model ⊗[S] A) k hb
  obtain ⟨x,hx⟩ := Content.integral_from_model hh
  refine ⟨x,τ.injective ?_⟩
  exact hx.symm

include he hf in
omit [IsIntegrallyClosedIn S A] in
lemma integral_descent (hR : SwanSeminormal A) (hs : SwanSeminormal B)
    (hres : ∀ q : Ideal B, [q.IsPrime] → PerfectField q.ResidueField)
    {u : D.Model} (hu : ∀ i, D.At A i u) :
    ∃ b : B, IsIntegral S b ∧ f b = j u := by
  have : IsReduced (L) := reduced_of_swan (Content.etale_swan (B := (L)) hR)
  obtain ⟨b,hb⟩ := D.descend (A := A) (M := (L)) (b := e (AdjoinRoot.root _)) (j) f hf (D.tensor_injective he f hf hs) hs hres hu
  refine ⟨b,?_,hb⟩
  exact reflect (T := (L)) (M := D.Model) (f.restrictScalars S) (j)
    (D.tensor_injective he f hf hs) hb

variable {p : ℕ} [hp : Fact p.Prime] [Nontrivial S] [TauCeti.Perfectoid.IsIntegralPerfectoid p S]

include he in
theorem integral_root (hR : SwanSeminormal A) (hs : SwanSeminormal B)
    (hres : ∀ q : Ideal B, [q.IsPrime] → PerfectField q.ResidueField)
    {v : S} (hv : v^(p*p) ∣ (p:S)) (ha : Adjust p A v) (hvu : IsUnit (algebraMap S A v))
    (b : B) (hb : IsIntegral S b) :
    ∃ y z : B, IsIntegral S y ∧ IsIntegral S z ∧ b - y^p = algebraMap S B (v^p)*z := by
  obtain ⟨k,hk⟩ := D.tensor_exists hR he
  obtain ⟨x,hx⟩ := D.integral_preimage k hb
  have hx' := D.constant_at he k hk hx
  obtain ⟨y,hy,z,hz⟩ := D.root hv ha x hx'
  have hz' (i) : D.At A i z := by
    intro K _ _ _ _ _ g l hg hl
    have hg' : IsUnit (algebraMap S K (v^p)) := by
      rw [IsScalarTower.algebraMap_apply S A K,map_pow]
      exact (hvu.pow p).map _
    apply hg'.mul_right_inj.mp
    conv_lhs => rw [←g.commutes,←map_mul]
    conv_rhs => rw [←l.commutes,←map_mul]
    rw [←hz,map_sub,map_sub,map_pow,map_pow,
      hx' i K g l hg hl,hy i K g l hg hl]
  obtain ⟨y',hi,he'⟩ := D.integral_descent he k hk hR hs hres hy
  obtain ⟨z',hi',he''⟩ := D.integral_descent he k hk hR hs hres hz'
  exact ⟨y',z',hi,hi',identity (T := (L)) (M := D.Model) (k.restrictScalars S) (j)
    (D.tensor_injective he k hk hs) hx he' he'' hz⟩

end ScottishTwenty.Critical.Data
end
