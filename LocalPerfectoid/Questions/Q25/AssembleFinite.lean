module
public import LocalPerfectoid.Questions.Q25.PushLift
public import LocalPerfectoid.Questions.Q25.AlgebraFinite
import TauCeti.RingTheory.Huber.Pair.Finite.MonicRelation

/-! # Effective descent of finite adic affinoids -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Descent
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology TensorProduct

variable {A B C D U V W : Type}
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] [CompleteSpace B] [T2Space B]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
    [IsTateRing C] [CompleteSpace C] [T2Space C]
    [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
    [IsTateRing D] [CompleteSpace D] [T2Space D]
    [CommRing U] [UniformSpace U] [IsUniformAddGroup U] [IsTopologicalRing U]
    [IsTateRing U] [CompleteSpace U] [T2Space U]
    [CommRing V] [UniformSpace V] [IsUniformAddGroup V] [IsTopologicalRing V]
    [IsTateRing V] [CompleteSpace V] [T2Space V]
    [CommRing W] [UniformSpace W] [IsUniformAddGroup W] [IsTopologicalRing W]
    [IsTateRing W] [CompleteSpace W] [T2Space W]
    {S : Pair A} {T : Pair B} {L : Pair C} {N : Pair D}
    {P : Pair U} {Q : Pair V} {H : Pair W}
    [IsStronglyNoetherian A] [IsStronglyNoetherian D]
    (l : S.Hom T) (r : S.Hom L) (p : T.Hom N) (q : L.Hom N)
    (f : T.Hom P) (g : L.Hom Q) (k : N.Hom H) (m : P.Hom H) (n : Q.Hom H)

/-- Compatible finite affinoids over an effective square assemble to a finite
sheafy affinoid. Its two restrictions realize the prescribed pushouts. -/
theorem assemble (hc : p.comp l = q.comp r) (hm : m.comp f = k.comp p) (hn : n.comp g = k.comp q)
    (he : Effective l.toRingHom r.toRingHom p.toRingHom q.toRingHom)
    (hf : f.IsFinite) (hg : g.IsFinite) (hw : IsSheafyForEveryPresentation H.plus)
    (hp : Push p f k m) (hq : Push q g k n) :
    ∃ (E : Type) (_ : CommRing E) (_ : UniformSpace E) (_ : IsUniformAddGroup E)
      (_ : IsTopologicalRing E) (_ : IsTateRing E) (_ : CompleteSpace E) (_ : T2Space E)
      (_ : IsStronglyNoetherian E) (Z : Pair E) (_ : IsSheafyForEveryPresentation Z.plus)
      (u : S.Hom Z) (a : Z.Hom P) (b : Z.Hom Q),
        u.IsFinite ∧ a.comp u = f.comp l ∧ b.comp u = g.comp r ∧
          m.comp a = n.comp b ∧ Push l u f a ∧ Push r u g b := by
  have hc' := congrArg Pair.Hom.toRingHom hc
  have hm' := congrArg Pair.Hom.toRingHom hm
  have hn' := congrArg Pair.Hom.toRingHom hn
  simp only [Pair.Hom.toRingHom_comp] at hc' hm' hn'
  let : Algebra A B := l.toRingHom.toAlgebra
  let : Algebra A C := r.toRingHom.toAlgebra
  let : Algebra B D := p.toRingHom.toAlgebra
  let : Algebra C D := q.toRingHom.toAlgebra
  let : Algebra A D := (p.toRingHom.comp l.toRingHom).toAlgebra
  have : IsScalarTower A B D := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A C D := IsScalarTower.of_algebraMap_eq' hc'
  let : Algebra B U := f.toRingHom.toAlgebra
  let : Algebra C V := g.toRingHom.toAlgebra
  let : Algebra A U := (f.toRingHom.comp l.toRingHom).toAlgebra
  let : Algebra A V := (g.toRingHom.comp r.toRingHom).toAlgebra
  have : IsScalarTower A B U := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A C V := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra D W := k.toRingHom.toAlgebra
  let : Algebra B W := (k.toRingHom.comp p.toRingHom).toAlgebra
  let : Algebra C W := (k.toRingHom.comp q.toRingHom).toAlgebra
  have : IsScalarTower B D W := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower C D W := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite B U := hf.finite
  have : Module.Finite C V := hg.finite
  let M : U →ₐ[B] W := { m.toRingHom with
    commutes' := fun x ↦ RingHom.congr_fun hm' x }
  let J : V →ₐ[C] W := { n.toRingHom with
    commutes' := fun x ↦ RingHom.congr_fun hn' x }
  have hp' := (hp.base_change hw rfl rfl rfl M rfl hf).1
  have hq' := (hq.base_change hw rfl rfl rfl J rfl hg).1
  obtain ⟨hfin, hl, hr⟩ := Effective.join (A := A) (D := D) M J hp' hq' he
  let E := joined A D M J
  have : Module.Finite A ↥E := hfin
  obtain ⟨iE, ia, it, ir, ic, ih, _, isn, Z, hZ, u, hu, huf⟩ := finite_model S ↥E
  let : TopologicalSpace ↥E := iE.toTopologicalSpace
  let α : ↥E →ₐ[A] U := (AlgHom.fst A U V).comp E.val
  let β : ↥E →ₐ[A] V := (AlgHom.snd A U V).comp E.val
  have hα : α.toRingHom.comp u.toRingHom = (f.comp l).toRingHom := by
    rw [hu, Pair.Hom.toRingHom_comp]
    exact α.comp_algebraMap
  have hβ : β.toRingHom.comp u.toRingHom = (g.comp r).toRingHom := by
    rw [hu, Pair.Hom.toRingHom_comp]
    exact β.comp_algebraMap
  obtain ⟨a, ha⟩ := finite_lift huf hu (f.comp l) α.toRingHom hα
  obtain ⟨b, hb⟩ := finite_lift huf hu (g.comp r) β.toRingHom hβ
  refine ⟨↥E, inferInstance, iE, ia, it, ir, ic, ih, isn, Z, hZ, u, a, b, huf, ?_, ?_, ?_, ?_, ?_⟩
  · apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, ha, hα]
  · apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, hb, hβ]
  · apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp, ha, hb]
    exact RingHom.ext fun x ↦ x.property
  · exact Push.of_base_change rfl hu rfl α ha.symm hf hl
  · exact Push.of_base_change rfl hu rfl β hb.symm hg hr

end ScottishTwentyFive.Eventual.Descent
end
