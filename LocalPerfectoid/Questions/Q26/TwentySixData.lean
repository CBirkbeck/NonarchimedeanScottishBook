module

public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Huber.Pair

/-! # Integral elements and a prime for Problem 26 -/

@[expose] public section

namespace ScottishTwentySix
open TauCeti.Huber

/-- Integral elements for the ambient field and for two charts.
The prime gives a point outside the union of the charts. -/
structure Data (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] where
  S : Pair K
  U : Pair K
  V : Pair K
  u : S.plus
  v : S.plus
  norm_u : ‖(u : K)‖ = 1
  norm_v : ‖(v : K)‖ = 1
  inter : S.plus = U.plus ⊓ V.plus
  inv_u : (u : K)⁻¹ ∈ U.plus
  inv_v : (v : K)⁻¹ ∈ V.plus
  prime : Ideal S.plus
  isPrime : prime.IsPrime
  u_mem : u ∈ prime
  v_mem : v ∈ prime
  small : ∀ a : S.plus, ‖(a : K)‖ < 1 → a ∈ prime

end ScottishTwentySix
