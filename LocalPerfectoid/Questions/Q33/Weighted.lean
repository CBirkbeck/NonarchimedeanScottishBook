module

public import LocalPerfectoid.Questions.Q33.RootWitt
public import LocalPerfectoid.Questions.Q33.Bridge
public import LocalPerfectoid.Questions.Q33.WittSheafy

/-! # Sheafiness of Witt vectors by weighted Laurent extension -/

@[expose] public section
namespace ScottishThirtyThree
open TauCeti.Huber

variable (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] [CharP S p] [PerfectRing S p]
    (x : S) [IsAdicComplete (Ideal.span {x}) S]

local notation "W" => WittVector p S
local notation "D" => Roots.D0 p W

set_option maxHeartbeats 1500000

/-- The normed Witt presentation inherits sheafiness from a complete
perfectoid Laurent extension by the coefficient of integral p-degree
and zero Laurent degree. -/
theorem sheafy_normed [Nontrivial S] :
    letI := Witt.normed p x
    letI := Witt.huber p x
    IsSheafyRing W := by
  let := Witt.normed p x
  have := Witt.huber p x
  have := Witt.complete p x
  let := WittRoots.normed p x
  have := WittRoots.ultra p x
  have := WittRoots.normOne p x
  have hp : ‖(p:D)‖ = Real.exp (-1) := WittRoots.prime p x
  refine Laurent.sheafy p (WittRoots.prime_pow p x) hp.le ?_
    (Witt.ideal p x) (Witt.isAdic p x) (Witt.fg p x) (fun _ _ ↦ Witt.small_le p x)
    (algebraMap W D) (Roots.proj p W).toAddMonoidHom (WittRoots.norm_map p x)
    (Witt.le_one p x) (Roots.proj_algebraMap p W) ?_ (WittRoots.norm_proj p x)
  · intro a
    obtain ⟨b,hb⟩ := WittRoots.approx p x a
    exact ⟨b,by rw [norm_sub_rev,← hp];exact hb⟩
  · intro a b
    change Roots.proj p W (algebraMap W D a * b) = a * Roots.proj p W b
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]

end ScottishThirtyThree
