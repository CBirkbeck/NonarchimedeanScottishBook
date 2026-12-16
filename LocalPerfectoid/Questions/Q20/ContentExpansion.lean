module
public import LocalPerfectoid.Questions.Q20.ContentAdvance
public import LocalPerfectoid.Questions.Q20.ContentDivide
public import LocalPerfectoid.Questions.Q20.ContentCancel

/-! # Integral approximants to a scalar coefficient -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti.Perfectoid Kummer

variable {p : ℕ} [hp : Fact p.Prime] {S T : Type} [CommRing S] [IsIntegralPerfectoid p S]
    [CommRing T] [Algebra S T] {n r M : ℕ} {d : S} {v : T}
    (hs : SwanSeminormal T) (hn : 0 < n) (hv : algebraMap S T d ∣ v^n)
    (l : T →ₗ[S] S) (D : Data p S)

include hs hn hv in
lemma expansion (hr : 2*n ≤ r+1) (α : S) (hα : α^(r+1) ∣ (p:S))
    (e k : ℕ) (hk : 0 < k) (hL : r+1 ∣ p^k) (hM : (r+1)*M ≤ p^k)
    (i : ℕ) (hi : i < M) :
    ∃ Y R : S, (D.t e)^i * d * l v = d * Y + R * l v ∧
      OrderCut d 1 (2*(r+1)) Y ∧
      OrderCut d ((r+1)*M-1-i) ((r+1)*M) R ∧ (α^i)^(r+1) ∣ R := by
  have hr' : 0 < r := by omega
  have hM' : 0 < M := by omega
  have hb : 0 < (r+1)*M := by positivity
  induction i with
  | zero =>
    refine ⟨0,d,by ring,OrderCut.zero _ _ _ (by positivity),⟨1,by decide,?_⟩,by simp⟩
    rw [Nat.sub_zero,mul_one,mul_one,Nat.sub_add_cancel hb]
  | succ i ih =>
    obtain ⟨Y,R,hY,hY',hR,hα'⟩ := ih (by omega)
    let a := (r+1)*M-1-(i+1)
    have hle : r*M ≤ a := by unfold a;rw [add_mul,one_mul];omega
    rw [show (r+1)*M-1-i = a+1 by unfold a;rw [add_mul,one_mul];omega] at hR
    obtain ⟨y,z,hz,hy,hz',hd⟩ := advance D e k hk hb
      (show a ≤ p^k by unfold a; omega) hL hα hR hα'
    have hu := hy.relax hle
    obtain ⟨c,hc⟩ := coefficient_divide hs hn hv l hM' hr hu
      (y := y^r) (by rw [pow_right_comm])
    refine ⟨D.t e * Y + y*c,z,?_,?_,hz',by rw [pow_succ α i];exact hd⟩
    · rw [pow_succ']
      calc
        _ = D.t e * ((D.t e)^i * d * l v) := by ring
        _ = D.t e * (d * Y) + (D.t e * R) * l v := by rw [hY];ring
        _ = D.t e * (d * Y) + y * (y^r * l v) + z * l v := by rw [hz,pow_succ'];ring
        _ = _ := by rw [hc];ring
    apply OrderCut.add (by positivity) (hY'.factor (dvd_mul_left _ _))
    apply OrderCut.factor _ (dvd_mul_right _ _)
    exact hu.small_part hb (by nlinarith [Nat.mul_le_mul_right M hr'])

end ScottishTwenty.Content
end
