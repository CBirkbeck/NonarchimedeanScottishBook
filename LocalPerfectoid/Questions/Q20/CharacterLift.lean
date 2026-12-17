module
public import LocalPerfectoid.Questions.Q20.CharacterField
public import LocalPerfectoid.Questions.Q20.RadicalFibres

/-! # The full family of conjugate evaluations on a radical seminormalization -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tame
open Polynomial Function Finset

variable {m : ℕ} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    [Algebra A B] [Algebra B R] {a : A} {j : AdjoinRoot (X ^ m - C a) →ₐ[A] B}
    (hj : SwanMap j.toRingHom)
local notation "t" => j (AdjoinRoot.root (X ^ m - C a))

include hj in
lemma unique_at_root {K : Type} [CommRing K] [IsReduced K] (f g : B →+* K)
    (hfg : f.comp (algebraMap A B) = g.comp (algebraMap A B)) (ht : f t = g t) :
    f = g := by
  apply hj.unique
  have h : f.comp j.toRingHom = g.comp j.toRingHom := by
    refine AdjoinRoot.ringHom_ext ?_ ht
    apply RingHom.ext
    intro x
    change f (j (algebraMap A _ x)) = g (j (algebraMap A _ x))
    rw [j.commutes]
    exact DFunLike.congr_fun hfg x
  exact fun c ↦ DFunLike.congr_fun h c

lemma root_eq : (t) ^ m = algebraMap A B a := by
  have h : AdjoinRoot.mk (X ^ m - C a) (X ^ m - C a) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  rw [← map_pow, sub_eq_zero.mp h]
  exact j.commutes a

include hj in
lemma lifts [Algebra.IsIntegral B R] [IsReduced R]
    (hs : SwanSeminormal B) (hi : Injective (algebraMap B R)) (hr : SwanSeminormal R)
    (z : R) (hw : z ^ m = 1)
    (hz : ∀ i : ℕ, (∑ k ∈ range m, (z ^ i) ^ k) = if m ∣ i then (m : R) else 0) :
    ∃ F : Fin m → B →+* R,
      (∀ i a, F i (algebraMap A B a) = algebraMap B R (algebraMap A B a)) ∧
      (∀ i, F i t = z ^ i.val * algebraMap B R t) ∧
      (∀ x k, ∃ b, algebraMap B R b = ∑ i, (z ^ i.val) ^ (k : ℕ) * F i x) := by
  let L := lattice (m := m) B z
  let : Algebra A L := ((algebraMap B L).comp (algebraMap A B)).toAlgebra
  let w : L := ⟨weights z m, Envelope.le _ (show weights z m ∈ family B z from ⟨X, aeval_X _⟩)⟩
  have he : w ^ m = 1 := by
    apply Subtype.ext
    funext i
    change (z ^ i.val) ^ m = 1
    rw [pow_right_comm, hw, one_pow]
  let y := w * algebraMap B L t
  have hy : aeval y (X ^ m - C a) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    unfold y
    rw [mul_pow, he, one_mul, ← map_pow, root_eq]
    exact sub_self _
  let φ := AdjoinRoot.liftAlgHom (X ^ m - C a) (Algebra.ofId A L) y hy
  obtain ⟨G, hG⟩ := hj.algebra_lift (lattice_swan B z hr) φ
  let F (i : Fin m) := (Pi.evalRingHom (fun _ : Fin m ↦ R) i).comp
    (L.val.toRingHom.comp G.toRingHom)
  refine ⟨F, fun i b ↦ ?_, fun i ↦ ?_, fun x k ↦ ?_⟩
  · exact congrArg (fun v : L ↦ v.val i) (G.commutes b)
  · have h : G t = y := (hG _).trans (AdjoinRoot.liftAlgHom_root _ _ _ _)
    exact congrArg (fun v : L ↦ v.val i) h
  · exact sum_lattice z hz hi hs (w ^ k * G x)

end ScottishTwenty.Tame
end
