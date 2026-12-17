module

public import LocalPerfectoid.Questions.Q39.Transfer
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback

/-! # Naturality of integral transfer for a change of site -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Transfer

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AddCommGrpCat

universe w w₁ w₂

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {D : Type*} [Category* D] {K : GrothendieckTopology D}
  [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
  [HasExt.{w₁} (Sheaf J AddCommGrpCat.{w})] [HasExt.{w₂} (Sheaf K AddCommGrpCat.{w})]
  (pb : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w}) [pb.Additive]
  [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
  (c : (constantSheaf K AddCommGrpCat.{w}).obj (of (ULift ℤ)) ⟶
    pb.obj ((constantSheaf J AddCommGrpCat.{w}).obj (of (ULift ℤ))))

/-- Pullback on cohomology followed by change of coefficients. -/
def pull {F : Sheaf J AddCommGrpCat.{w}} {G : Sheaf K AddCommGrpCat.{w}}
    (a : pb.obj F ⟶ G) (k : ℕ) : H F k →+ H G k :=
  (H.map a k).comp (H.pullback pb c F k)

variable {F Q : Sheaf J AddCommGrpCat.{w}} {G P : Sheaf K AddCommGrpCat.{w}}
    {s : F ⟶ F} {r : F ⟶ Q} {t : G ⟶ G} {w₁ : G ⟶ P}
    {e : s ≫ r = 0} {d : t ≫ w₁ = 0}
    (h : (ShortComplex.mk s r e).ShortExact) (h' : (ShortComplex.mk t w₁ d).ShortExact)
    (a : pb.obj F ⟶ G) (b : pb.obj Q ⟶ P)
    (comm : a ≫ t = pb.map s ≫ a) (red : a ≫ w₁ = pb.map r ≫ b)

include comm in
theorem pull_comm (k : ℕ) (x : H F k) :
    pull pb c a k (H.map s k x) = H.map t k (pull pb c a k x) := by
  simp only [pull, AddMonoidHom.comp_apply, H.pullback_naturality, ← H.map_comp_apply, comm]

include red in
theorem pull_reduce (k : ℕ) (x : H F k) :
    pull pb c b k ((sheaf s r h).reduce k x) =
      (sheaf t w₁ h').reduce k (pull pb c a k x) := by
  simp only [sheaf, pull, AddMonoidHom.comp_apply, H.pullback_naturality, ← H.map_comp_apply, red]

include comm red in
theorem pull_connect (k : ℕ) (x : H Q k) :
    pull pb c a (k + 1) ((sheaf s r h).connect k x) =
      (sheaf t w₁ h').connect k (pull pb c b k x) := by
  let φ : (ShortComplex.mk s r e).map pb ⟶ ShortComplex.mk t w₁ d :=
    ShortComplex.homMk a a b comm red
  exact H.map_pullback_δ pb c h h' φ k (k + 1) rfl x

include comm red h h' in
/-- For a change of site, a single comparison modulo the regular
endomorphism suffices for positive integral cohomology. -/
theorem pull_integral
    (h₀ : Function.Surjective (pull pb c a 0))
    (hb : ∀ k, Function.Bijective (pull pb c b k))
    (ht : ∀ k y, ∃ n : ℕ, (H.map t (k + 1))^[n] y = 0)
    (hs : ∀ k x, ∃ n : ℕ, (H.map s (k + 1))^[n] x = 0)
    (k : ℕ) : Function.Bijective (pull pb c a (k + 1)) :=
  integral (sheaf s r h) (sheaf t w₁ h') (pull pb c a) (pull pb c b)
    (pull_comm pb c a comm) (pull_reduce pb c h h' a b red) (pull_connect pb c h h' a b comm red)
    h₀ hb ht k (hs k)

end ScottishThirtyNine.Transfer
end
