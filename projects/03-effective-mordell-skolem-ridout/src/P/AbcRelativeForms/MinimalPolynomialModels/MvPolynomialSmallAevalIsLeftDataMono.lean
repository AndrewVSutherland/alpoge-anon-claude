module
public import P.FixedDegreeWittMethod.BlowupSubstitution.Frame

@[expose] public section

namespace Arithmetic.WittVectorMethod.NumberFieldSide

theorem powBoundInProof_352 {X X' b b' : ℕ} (hX : 1 ≤ X) (ecInProof_2 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  (Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left ecInProof_2 b')

theorem MatrixDerivationCondition.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : MatrixDerivationCondition X b P) (hX : 1 ≤ X)
    (ecInProof_2 : X ≤ X') (hb : b ≤ b') : MatrixDerivationCondition X' b' P :=
  ⟨h.1.trans hb, h.2.trans (powBoundInProof_352 hX ecInProof_2 hb)⟩

theorem NatDegreeCoeffCondition.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : NatDegreeCoeffCondition X b q) (hX : 1 ≤ X) (ecInProof_2 : X ≤ X') (hb : b ≤ b') : NatDegreeCoeffCondition X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX ecInProof_2 hb⟩

def MvPolynomialSmallAevalIsLeftData.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : MvPolynomialSmallAevalIsLeftData X b s r a) (hX : 1 ≤ X) (ecInProof_2 : X ≤ X')
    (hb : b ≤ b') : MvPolynomialSmallAevalIsLeftData X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (powBoundInProof_352 hX ecInProof_2 hb),
    fun i j => (S.inv.2.2.2 i j).trans (powBoundInProof_352 hX ecInProof_2 hb)⟩
  scale := S.scale
  hScaleDistinct := ⟨S.hScaleDistinct.1, S.hScaleDistinct.2.trans (powBoundInProof_352 hX ecInProof_2 hb)⟩
  eqn := S.eqn
  eqnMonic := fun i => ⟨(S.eqnMonic i).1, (S.eqnMonic i).2.1.mono hX ecInProof_2 hb, (S.eqnMonic i).2.2⟩

theorem monoInProof_8 : ArithmeticSubmoduleMatrixCondition_4 :=
  ⟨fun _ _ _ _ _ _ _ _ S hX ecInProof_2 hb => ⟨S.mono (by omega) ecInProof_2 hb, rfl⟩,
    fun _ _ _ _ _ _ hX ecInProof_2 hκ ⟨H, h0, hs, he⟩ => ⟨H, h0, hs.mono (by omega) ecInProof_2 hκ, he⟩⟩

end Arithmetic.WittVectorMethod.NumberFieldSide
