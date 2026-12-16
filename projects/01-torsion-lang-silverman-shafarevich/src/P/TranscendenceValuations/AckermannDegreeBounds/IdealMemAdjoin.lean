import P.TranscendenceValuations.AckermannDegreeBounds.UncurryTotalDegree
import P.TranscendenceValuations.AckermannDegreeBounds.ValuationPowLePowRight
set_option autoImplicit false

namespace SmallPointsDescent.MapsIsHomogeneousXPowTheory
attribute [local irreducible] EffectiveElimination.iteratedTower
open EffectiveElimination
theorem ackBoundLe_2 (g : ℕ) : valuationLePow g ≤ T 20 g :=
  have a : ∀ {j}, Le j (T 0 g) g := Le.subInProof_2 (xBound_2 0 g)
  cMFieldProperties 9 0 (Le.mul (Le.mul Le.ackBound (Le.mul (Le.mul a a) (Le.add a Le.ackBound))) (Le.add (Le.pow (Le.add a Le.ackBound) a) Le.ackBound))
theorem isHomogeneousEqEval : RangeAdjoinCondition_2 := fun _ _ _ _ _ _ _ _ _ _ g _ _ f s a m ⟨_, p0, p1, p2⟩ => by
  obtain ⟨Q, q0, -, -, q3Impl, q4Impl⟩ := lead p0 p1 p2
  obtain ⟨q, r1, r2, addBound⟩ := sMemEval f.1 (Nat.le_of_add_left_le f.2.1) f.2.2 s (Polynomial.leadingCoeff_ne_zero.2 q0) (q3Impl.trans (Nat.le_mul_self g))
  obtain ⟨p, t1, t2⟩ := addBound a m (mul_comm a _ ▸ (q4Impl.up (Nat.le_mul_self g)).valuationLtOne)
  exact ⟨p, q, t1.trans (ackBoundLe_2 g), r1.trans (ackBoundLe_2 g), r2, t2⟩
theorem idealMemAdjoin : IsOfFinAddOrderLinearIndependent := fun _ _ _ _ _ _ _ _ _ _ cr _ _ g l _ _ f f' u => by
  obtain ⟨Δ, d0, d1, d2⟩ := den ((Fintype.card_fin l).ge.trans (Nat.le_of_add_left_le f'.2.1)) f'.2.2
  obtain ⟨q, r1, r2, addBound⟩ := sMemEval f.1 (Nat.le_of_add_left_le f.2.1) f.2.2 u d0 d1
  exact ⟨q, boxInProof (r1.trans (ackBoundLe_2 g)), r2, fun γ m e e0 h => (addBound γ m (valueEqZero_174 f.1 cr.dual ((map_ne_zero_iff _ f.1).2 d0) (ValuationSubringValuationCondition.mNePolynomial d1) d2 e0 h)).imp
    fun _ p => ⟨boxInProof (p.1.trans (ackBoundLe_2 g)), p.2⟩⟩
end SmallPointsDescent.MapsIsHomogeneousXPowTheory
